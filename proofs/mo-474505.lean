import OMAStatements.S_mo_474505
import Mathlib

-- Problem: mo-474505
-- Upstream: https://mathoverflow.net/questions/474505
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_474505
open OMA.S_mo_474505 DihedralGroup Filter Topology
open scoped ENNReal
noncomputable section
abbrev D := DihedralGroup 0
abbrev B := Linf D

abbrev z (i : ZMod 0) : ℤ := i

def q : D → ℝ
  | r i | sr i => (z i : ℝ)

lemma fg : Group.FG D := by
  refine ⟨⟨{r 1, sr 0}, ?_⟩⟩
  let H := Subgroup.closure (↑({r 1, sr 0} : Finset D) : Set D)
  have hr (i : ℤ) : (r i : D) ∈ H := by
    have he : (r 1 : D) ^ i = r i := r_one_zpow (n := 0) i
    rw [← he]
    exact H.zpow_mem (Subgroup.subset_closure (by simp)) _
  apply top_unique
  rintro (i|i) _
  · exact hr i
  · have h := H.mul_mem (show sr 0 ∈ H from Subgroup.subset_closure (by simp)) (hr i)
    simpa [H, sr_mul_r] using h

lemma coarse : IsCoarseQuotientMap q := by
  constructor
  · rintro (i|i) <;> refine ⟨|(z i : ℝ)|, ?_⟩ <;> rintro (j|j) <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, q] <;>
      simp only [show ∀ a b : ZMod 0, z (a+b) = z a + z b from fun _ _ => rfl,
        show ∀ a b : ZMod 0, z (a-b) = z a - z b from fun _ _ => rfl,
        Int.cast_add, Int.cast_sub, add_sub_cancel_right, sub_sub_cancel_left, abs_neg, le_refl]
  refine ⟨1, fun t _ => ?_⟩
  let S := Finset.Icc (⌊-t⌋) (⌊t⌋)
  refine ⟨S.image (fun i : ℤ => (r i : D)) ∪ S.image (fun i : ℤ => (r (-i) : D)), ?_⟩
  intro x y hy
  let k := ⌊y - q x⌋
  have hk : k ∈ S := Finset.mem_Icc.mpr
    ⟨Int.floor_mono (abs_lt.mp hy).1.le, Int.floor_mono (abs_lt.mp hy).2.le⟩
  have e : |(k : ℝ) + q x - y| ≤ 1 := by
    unfold k
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (y - q x), Int.lt_floor_add_one (y - q x)]
  cases x with
  | r j =>
    refine ⟨r k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk), ?_⟩
    change |((k + (z j) : ℤ) : ℝ) - y| ≤ 1
    rw [Int.cast_add]
    exact e
  | sr j =>
    refine ⟨r (-k), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk), ?_⟩
    change |(((z j) - -k : ℤ) : ℝ) - y| ≤ 1
    rw [sub_neg_eq_add, add_comm, Int.cast_add]
    exact e

def avg (f : ℤ → ℝ) (i : ℤ) (n : ℕ) :=
  (∑ j ∈ Finset.range n, f (i + j)) / n

lemma shift (f : ℤ → ℝ) (C : ℝ) (hf : ∀ i, |f i| ≤ C) (i : ℤ) :
    Tendsto (fun n => avg f i n - avg f 0 n) atTop (𝓝 0) := by
  have step (k : ℤ) : Tendsto (fun n => avg f (k+1) n - avg f k n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_natCast_atTop_atTop.const_div_atTop (C+C)) (fun n => norm_nonneg _) ?_
    intro n
    simp only [avg, sub_zero, ← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    have h := Finset.sum_range_sub (fun j : ℕ => f (k+j)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h
    simp_rw [show ∀ j : ℕ, k + 1 + j = k + (j + 1) by intro j; ring]
    rw [h, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hf _) (hf _))) (by positivity)
  induction i using Int.induction_on with
  | zero => simp
  | succ k ih => simpa using (step k).add ih
  | pred k ih => simpa using ih.sub (step (-↑k-1))

lemma bound (f : B) (x : D) : |f x| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by simp) f x

def U := Ultrafilter.of (atTop : Filter ℕ)

lemma avlim (a : ℤ → D) (f : B) :
    ∃ b : ℝ, ∀ i, Tendsto (avg (fun j => f (a j)) i) (U : Filter ℕ) (𝓝 b) := by
  let g := fun j => f (a j)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hm : Set.Icc (-‖f‖) ‖f‖ ∈ Ultrafilter.map (avg g 0) U := by
    apply Ultrafilter.mem_map.mpr
    change ∀ᶠ n in (U : Filter ℕ), avg g 0 n ∈ Set.Icc (-‖f‖) ‖f‖
    filter_upwards [hu (eventually_gt_atTop 0)] with n hn
    apply abs_le.mp
    rw [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range n, ‖f‖ := Finset.sum_le_sum fun j _ => bound f (a (0+j))
      _ = _ := by simp [mul_comm]
  obtain ⟨b, _, hb⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hb
  change Tendsto (avg g 0) (U : Filter ℕ) (𝓝 b) at hb
  refine ⟨b, fun i => ?_⟩
  simpa [g] using ((shift g ‖f‖ (fun j => bound f (a j)) i).mono_left hu).add hb

lemma compact : IsCompact (invariantMeans D) := by
  have hc : IsClosed (invariantMeans D) := by
    simp only [invariantMeans, Set.ofPred_and, Set.ofPred_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
    all_goals first | apply isClosed_eq <;> fun_prop | apply isClosed_le <;> fun_prop
  refine (isCompact_Icc (a := fun f : B => -‖f‖) (b := fun f => ‖f‖)).of_isClosed_subset hc ?_
  rintro ν ⟨ha, hs, hp, ho, _⟩
  have pos (f : B) (c : ℝ) (h : ∀ x, 0 ≤ c * f x + ‖f‖) : 0 ≤ c * ν f + ‖f‖ := by
    have e := hp (c • f + ‖f‖ • (1 : B)) (fun x => by
      change 0 ≤ c * f x + ‖f‖ * 1
      simpa using h x)
    rwa [ha, hs, hs, ho, mul_one] at e
  constructor
  · intro f
    have h := pos f 1 (fun x => by linarith [(abs_le.mp (bound f x)).1])
    change -‖f‖ ≤ ν f
    linarith
  · intro f
    have h := pos f (-1) (fun x => by linarith [(abs_le.mp (bound f x)).2])
    change ν f ≤ ‖f‖
    linarith

abbrev R (j : ℤ) : D := r j
abbrev S (j : ℤ) : D := sr j

def samples (f : B) (n : ℕ) :=
  (avg (fun j => f (R j)) 0 n + avg (fun j => f (S j)) 0 n) / 2

lemma nonempty : (invariantMeans D).Nonempty := by
  choose u hu using avlim R
  choose v hv using avlim S
  let m := fun f : B => (u f + v f) / 2
  have lim (f : B) : Tendsto (samples f) (U : Filter ℕ) (𝓝 (m f)) :=
    ((hu f 0).add (hv f 0)).div_const 2
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g
    apply tendsto_nhds_unique (lim _)
    apply ((lim f).add (lim g)).congr'
    filter_upwards with n
    have e (x : D) : (f+g) x = f x + g x := rfl
    simp only [samples, avg, e, Finset.sum_add_distrib]
    ring
  · intro c f
    apply tendsto_nhds_unique (lim _)
    apply ((lim f).const_mul c).congr'
    filter_upwards with n
    have e (x : D) : (c • f) x = c * f x := rfl
    simp only [samples, avg, e, ← Finset.mul_sum]
    ring
  · intro f hf
    apply ge_of_tendsto (lim f)
    filter_upwards with n
    unfold samples avg
    apply div_nonneg _ (by norm_num)
    exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by positivity))
      (div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by positivity))
  · apply tendsto_nhds_unique (lim _)
    apply tendsto_const_nhds.congr'
    have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    filter_upwards [hU (eventually_gt_atTop 0)] with n hn
    have e (x : D) : (1 : B) x = 1 := rfl
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp [samples, avg, e, hn']
  · rintro (i|i) f
    · apply tendsto_nhds_unique (lim _)
      apply (((hu f (-z i)).add (hv f (z i))).div_const 2).congr'
      filter_upwards with n
      have e (j : ℤ) : translate (r i) f (R j) = f (R (-z i + j)) := rfl
      have d (j : ℤ) : translate (r i) f (S j) = f (S (z i + j)) := by
        change f (S (j - -z i)) = _
        rw [sub_neg_eq_add, add_comm]
      simp only [samples, avg, e, d, zero_add]
    · apply tendsto_nhds_unique (lim _)
      unfold m
      rw [add_comm (u f)]
      apply (((hv f (z i)).add (hu f (-z i))).div_const 2).congr'
      filter_upwards with n
      have e (j : ℤ) : translate (sr i) f (R j) = f (S (z i + j)) := rfl
      have d (j : ℤ) : translate (sr i) f (S j) = f (R (-z i + j)) := by
        change f (R (j - z i)) = _
        rw [sub_eq_add_neg, add_comm]
      simp only [samples, avg, e, d, zero_add]

lemma flipSigma (s : D) : translate (sr 0) (sigma q coarse.1 s) = -sigma q coarse.1 s := by
  apply lp.ext
  funext x
  change q ((sr 0 : D)⁻¹ * x) - q (s⁻¹ * ((sr 0 : D)⁻¹ * x)) = -(q x - q (s⁻¹ * x))
  cases s <;> cases x <;>
    simp only [inv_sr, inv_r, sr_mul_r, sr_mul_sr, r_mul_r, r_mul_sr, zero_add, sub_zero] <;>
    simp only [q,
      show ∀ a b : ZMod 0, z (a+b) = z a + z b from fun _ _ => rfl,
      show ∀ a b : ZMod 0, z (a-b) = z a - z b from fun _ _ => rfl,
      Int.cast_add, Int.cast_sub] <;> ring

end
end OMA.Aux_mo_474505

open OMA.S_mo_474505 OMA.Aux_mo_474505 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474505.main) := by
  intro h
  let : Group.FG D := fg
  obtain ⟨ν, hν⟩ := compact.extremePoints_nonempty nonempty
  obtain ⟨s, hs⟩ := (h D q coarse ν hν).2
  obtain ⟨_, hsm, _, _, hinv⟩ := hν.1
  have he := hinv (DihedralGroup.sr 0) (sigma q coarse.1 s)
  rw [flipSigma, ← neg_one_smul ℝ, hsm] at he
  exact hs (by linarith)
