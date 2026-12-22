import OMAStatements.S_mo_484277
import Mathlib

-- ID: mo-484277
-- UTC: 2026-12-22T17:42:00Z
-- SHA: f7f5c0afc5884f6c7bb3d8552d76ee7bbef166ce
-- Upstream: 24daa73381595fbd0122a4d30b8f024780172466
-- Model: GPT-6

open OMA.S_mo_484277

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_484277.main := by
  have delta {n : ℕ} (a : Fin (n+2) → Point) (j : Fin (n+1)) :
      let b := a ∘ j.succ.succAbove
      pathLength a 1 = pathLength b 1 + dist (b j) (a j.succ) +
        ∑ i : Fin n, if i.castSucc = j then
          dist (a j.succ) (b i.succ) - dist (b j) (b i.succ) else 0 := by
    intro b
    have bj : b j = a j.castSucc := by simp [b]
    simp only [pathLength, Equiv.Perm.one_apply]
    rw [Fin.sum_univ_succAbove (fun i : Fin (n+1) => dist (a i.castSucc) (a i.succ)) j,
      bj, add_comm (∑ i : Fin n, dist (b i.castSucc) (b i.succ)) _, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy i.castSucc j with h|h|h
    · rw [if_neg h.ne, add_zero, Fin.succAbove_of_castSucc_lt _ _ h]
      unfold b
      simp only [Function.comp_apply]
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega), Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega)]
      rfl
    · subst j
      rw [if_pos rfl, Fin.succAbove_castSucc_self, bj]
      have he : i.succ.castSucc = i.castSucc.succ := rfl
      have hb : b i.succ = a i.succ.succ := by
        unfold b
        simp only [Function.comp_apply]
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega)]
      rw [hb, he]
      ring
    · rw [if_neg h.ne', add_zero, Fin.succAbove_of_le_castSucc _ _ h.le]
      unfold b
      simp only [Function.comp_apply]
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega), Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega)]
      rfl
  have remove {n : ℕ} (a : Fin (n+2) → Point) (k : Fin (n+2))
      (hs : ∀ i, i ≠ k → ∀ j, j ≠ k →
        dist (a i) (a j) < dist (a i) (a k) + dist (a k) (a j)) :
      pathLength (a ∘ k.succAbove) 1 < pathLength a 1 := by
    induction k using Fin.cases with
    | zero =>
      have h := hs 1 (by simp) 1 (by simp)
      rw [dist_self, dist_comm (a 1)] at h
      simp only [pathLength, Equiv.Perm.one_apply, Function.comp_apply, Fin.succAbove_zero]
      rw [Fin.sum_univ_succ]
      change _ < dist (a 0) (a 1) + ∑ i : Fin n, dist (a i.castSucc.succ) (a i.succ.succ)
      linarith
    | succ j =>
      rw [delta a j]
      let b := a ∘ j.succ.succAbove
      have strict (u v : Fin (n+1)) : dist (b u) (b v) <
          dist (b u) (a j.succ) + dist (a j.succ) (b v) :=
        hs _ (Fin.succAbove_ne _ _) _ (Fin.succAbove_ne _ _)
      by_cases hj : j = Fin.last n
      · have none (i : Fin n) : i.castSucc ≠ j := by rw [hj]; exact Fin.castSucc_ne_last _
        simp only [if_neg (none _), Finset.sum_const_zero, add_zero]
        have h := strict j j
        rw [dist_self, dist_comm (a j.succ)] at h
        exact lt_add_of_pos_right _ (by change 0 < dist (b j) _; linarith)
      · obtain ⟨l, rfl⟩ : ∃ l : Fin n, l.castSucc = j := ⟨⟨j.val, by have := j.isLt; simp [Fin.ext_iff] at hj; omega⟩, by ext; simp⟩
        simp only [Fin.castSucc_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        unfold b at strict
        linarith [strict l.castSucc l.succ]

  have reinsert {n : ℕ} (p : Fin (n+2) → Point) (σ : Equiv.Perm (Fin (n+2)))
      (k : Fin (n+2)) (j : Fin (n+1)) (h : p (σ k) = p (σ (k.succAbove j))) :
      shortestLength p ≤ pathLength (p ∘ σ ∘ k.succAbove) 1 := by
    let f : Fin (n+2) → Fin (n+2) :=
      Fin.insertNth (α := fun _ => Fin (n+2)) j.succ k k.succAbove
    have self : f j.succ = k := Fin.insertNth_apply_same _ _ _
    have rest (i : Fin (n+1)) : f (j.succ.succAbove i) = k.succAbove i :=
      Fin.insertNth_apply_succAbove _ _ _ _
    have surj : Function.Surjective f := by
      intro i
      by_cases hi : i = k
      · exact ⟨j.succ, self.trans hi.symm⟩
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨_, rest l⟩
    let τ := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp
      (Finite.injective_iff_surjective.mpr surj))).trans σ
    apply le_trans (Finset.inf'_le (pathLength p) (Finset.mem_univ τ))
    change pathLength (p ∘ σ ∘ f) 1 ≤ _
    rw [delta _ j]
    have eq : (p ∘ σ ∘ f) ∘ j.succ.succAbove = p ∘ σ ∘ k.succAbove := by
      funext i
      simp only [Function.comp_apply, rest]
    rw [eq, show (p ∘ σ ∘ f) j.succ = (p ∘ σ ∘ k.succAbove) j by
      simp only [Function.comp_apply, self, h]]
    simp

  have attain (n : ℕ) :
      ∃ p : Fin (n+1) → Point, (∀ i, p i ∈ disk) ∧
        ∀ q : Fin (n+1) → Point, (∀ i, q i ∈ disk) → shortestLength q ≤ shortestLength p := by
    let s := Set.univ.pi (fun _ : Fin (n+1) => disk)
    have hc : IsCompact s := isCompact_univ_pi (fun i => isCompact_closedBall _ _)
    have hn : s.Nonempty := ⟨fun _ => 0, by simp [s, Set.mem_pi, disk]⟩
    have cont : Continuous (fun p : Fin (n+1) → Point => shortestLength p) := by
      let F (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+1) → Point) := pathLength p σ
      have c : Continuous (Finset.univ.inf' Finset.univ_nonempty F) := by
        apply Continuous.finset_inf'
        intro i _
        unfold F pathLength
        fun_prop
      convert c using 1
      ext p
      rw [Finset.inf'_apply]
      rfl
    obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn hn cont.continuousOn
    exact ⟨p, fun i => hp i (Set.mem_univ _), fun q hq => hmax (show q ∈ s from fun i _ => hq i)⟩

  have lower (n : ℕ) (hn : 1 ≤ n) :
      ∃ p : Fin (n+1) → Point, Function.Injective p ∧ (∀ i, p i ∈ disk) ∧
        1/8 * Real.sqrt (n+1) ≤ shortestLength p := by
    let r := Real.sqrt (n+1)
    have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by simp)
    have hr2 : r^2 = n+1 := Real.sq_sqrt (by positivity)
    let m := ⌈r⌉₊
    have hm : r ≤ (m : ℝ) := Nat.le_ceil _
    have hm' : (m : ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith)
    have hcard : n+1 ≤ m*m := by
      have h : (n : ℝ)+1 ≤ (m : ℝ)*m := by nlinarith
      exact_mod_cast h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (n+1)) (β := Fin m × Fin m) (by simpa using hcard)
    let d : ℝ := 2*m
    have hd : 0 < d := by unfold d; linarith
    let f (i : Fin m) : ℝ := i.val / d
    let p (i : Fin (n+1)) : Point := !₂[f (e i).1, f (e i).2]
    have sep (i j : Fin m) (h : i ≠ j) : 1/d ≤ |f i - f j| := by
      unfold f
      rw [← sub_div, abs_div, abs_of_pos hd]
      apply div_le_div_of_nonneg_right _ hd.le
      rcases lt_or_gt_of_ne h with h|h
      · exact le_trans (by have a : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
                           linarith) (neg_le_abs _)
      · exact le_trans (by have a : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast h
                           linarith) (le_abs_self _)
    have bound (i j : Fin (n+1)) (h : i ≠ j) : 1/d ≤ dist (p i) (p j) := by
      rw [dist_eq_norm]
      by_cases a : (e i).1 = (e j).1
      · have b : (e i).2 ≠ (e j).2 := fun b => h (e.injective (Prod.ext a b))
        exact (sep _ _ b).trans (by simpa [p, Real.norm_eq_abs] using PiLp.norm_apply_le (p i - p j) 1)
      · exact (sep _ _ a).trans (by simpa [p, Real.norm_eq_abs] using PiLp.norm_apply_le (p i - p j) 0)
    refine ⟨p, ?_, ?_, Finset.le_inf' _ _ ?_⟩
    · intro i j hij
      by_contra h
      have := bound i j h
      rw [hij, dist_self] at this
      exact (not_le_of_gt (by positivity : 0 < 1/d)) this
    · intro i
      have small (j : Fin m) : (f j)^2 ≤ 1/4 := by
        have a : (j.val : ℝ) < m := by exact_mod_cast j.isLt
        have b : f j ≤ 1/2 := (div_le_iff₀ hd).mpr (by unfold d; linarith)
        have c : 0 ≤ f j := by unfold f; positivity
        nlinarith
      rw [disk, Metric.mem_closedBall, dist_zero_right]
      have a := EuclideanSpace.norm_sq_eq (p i)
      simp [Fin.sum_univ_two, p, Real.norm_eq_abs] at a
      change ‖(!₂[f (e i).1, f (e i).2] : Point)‖ ≤ 1
      nlinarith [small (e i).1, small (e i).2]
    · intro σ _
      calc
        _ ≤ ∑ _i : Fin n, 1/d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
          apply (le_div_iff₀ hd).mpr
          change 1/8*r*(2*(m:ℝ)) ≤ _
          have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [mul_le_mul_of_nonneg_right hm'.le (show 0 ≤ r by linarith)]
        _ ≤ _ := Finset.sum_le_sum fun i _ => bound _ _ (σ.injective.ne Fin.castSucc_lt_succ.ne)

  have upper (n : ℕ) (p : Fin (n+1) → Point) (hp : ∀ i, p i ∈ disk) :
      shortestLength p ≤ 40 * Real.sqrt (n+1) := by
    let r := Real.sqrt (n+1)
    have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by simp)
    have hr0 : 0 < r := by linarith
    have hr2 : r^2 = n+1 := Real.sq_sqrt (by positivity)
    let k (i : Fin (n+1)) := ⌊r * p i 0⌋
    let f (i : Fin (n+1)) : ℝ := 4 * k i + p i 1
    have coord (i : Fin (n+1)) (j : Fin 2) : -1 ≤ p i j ∧ p i j ≤ 1 := by
      have h := hp i
      rw [disk, Metric.mem_closedBall, dist_zero_right] at h
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p i) j).trans h)
    have floors (i : Fin (n+1)) : (k i : ℝ) ≤ r*p i 0 ∧ r*p i 0 < k i + (1:ℝ) :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have rangef (i : Fin (n+1)) : -4*r-5 ≤ f i ∧ f i ≤ 4*r+1 := by
      unfold f
      constructor <;> nlinarith [floors i, coord i 1,
        mul_le_mul_of_nonneg_left (coord i 0).1 hr0.le,
        mul_le_mul_of_nonneg_left (coord i 0).2 hr0.le]
    have edge (i j : Fin (n+1)) (h : f i ≤ f j) :
        dist (p i) (p j) ≤ 2*(f j - f i) + 1/r := by
      have aux : |p i 0 - p j 0| ≤ f j - f i + 1/r ∧ |p i 1 - p j 1| ≤ f j - f i := by
        unfold f at *
        rcases lt_trichotomy (k i) (k j) with a|a|a
        · have b : (k i : ℝ) + 1 ≤ k j := by exact_mod_cast a
          have c : 0 ≤ 1/r := by positivity
          constructor <;> rw [abs_le] <;> constructor <;>
            linarith [coord i 0, coord j 0, coord i 1, coord j 1]
        · have b := floors i
          rw [a] at b ⊢
          rw [a] at h
          have c : |p i 0 - p j 0| ≤ 1/r := by
            rw [le_div_iff₀ hr0, show |p i 0 - p j 0| * r = |(p i 0 - p j 0)*r| by rw [abs_mul, abs_of_pos hr0], abs_le]
            constructor <;> linarith [floors j]
          constructor
          · linarith
          · rw [abs_le]; constructor <;> linarith
        · have b : (k j : ℝ) + 1 ≤ k i := by exact_mod_cast a
          linarith [coord i 1, coord j 1]
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      apply le_trans (b := |p i 0 - p j 0| + |p i 1 - p j 1|)
      · apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity, by nlinarith [mul_nonneg (abs_nonneg (p i 0 - p j 0)) (abs_nonneg (p i 1 - p j 1))]⟩
      · linarith
    let σ := Tuple.sort f
    let g := f ∘ σ
    have tel : ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
      rw [Finset.sum_sub_distrib]
      linarith [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]
    apply le_trans (Finset.inf'_le (pathLength p) (Finset.mem_univ σ))
    calc
      _ ≤ ∑ i : Fin n, (2*(g i.succ - g i.castSucc) + 1/r) :=
        Finset.sum_le_sum fun i _ => edge _ _ (Tuple.monotone_sort f Fin.castSucc_lt_succ.le)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, tel, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
        have b : (n:ℝ)*1/r ≤ r := (div_le_iff₀ hr0).mpr (by nlinarith)
        change 2*(f (σ (Fin.last n)) - f (σ 0)) + _ ≤ 40*r
        linarith [rangef (σ (Fin.last n)), rangef (σ 0)]

  have fresh {n : ℕ} (p : Fin (n+1) → Point) (hp : ∀ i, p i ∈ disk) :
      ∃ z ∈ disk, ∀ i j, dist (p i) (p j) < dist (p i) z + dist z (p j) := by
    obtain ⟨x, hx, hnew⟩ := (Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).exists_notMem_finite
      (Set.finite_range (fun i => p i 0))
    let z : Point := !₂[x, Real.sqrt (1-x^2)]
    have hz : ‖z‖ = 1 := by
      have h := EuclideanSpace.norm_sq_eq z
      have hx2 : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
      simp [z, Fin.sum_univ_two, Real.norm_eq_abs, Real.sq_sqrt hx2] at h
      have hz0 := norm_nonneg z
      unfold z at *
      exact h.resolve_right (by linarith)
    have ne (i) : p i ≠ z := fun e => hnew ⟨i, by change p i 0 = x; rw [e]; rfl⟩
    refine ⟨z, by simp [disk, hz], fun i j => ?_⟩
    apply lt_of_le_of_ne (dist_triangle _ _ _)
    intro eq
    have h := mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp eq.symm)
    by_cases hij : p i = p j
    · rw [hij, segment_same] at h
      exact ne j (Eq.symm h)
    obtain ⟨a,b,ha,hb,hab,he⟩ := h
    have ha' : 0 < a := ha.lt_of_ne (by
      intro e
      have eb : b = 1 := by linarith
      exact ne j (by simpa [← e, eb] using he))
    have hb' : 0 < b := hb.lt_of_ne (by
      intro e
      have ea : a = 1 := by linarith
      exact ne i (by simpa [← e, ea] using he))
    have inside := (strictConvex_closedBall ℝ (0 : Point) 1).openSegment_subset
      (hp i) (hp j) hij (show z ∈ openSegment ℝ (p i) (p j) from ⟨a,b,ha',hb',hab,he⟩)
    rw [interior_closedBall _ one_ne_zero, Metric.mem_ball, dist_zero_right, hz] at inside
    exact lt_irrefl _ inside

  refine ⟨1/8, 40, by norm_num, by norm_num, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨p,hp,hmax⟩ := attain (n+1)
    obtain ⟨g,_,hg,hl⟩ := lower (n+1) hn
    refine ⟨p, ?_, hp, fun q _ hq => hmax q hq, hl.trans (hmax g hg), upper _ p hp⟩
    intro u v huv
    by_contra hne
    obtain ⟨z,hz,hstrict⟩ := fresh p hp
    let q := Function.update p u z
    have hq (i) : q i ∈ disk := by
      by_cases h : i = u
      · simpa [q, h] using hz
      · simpa [q, h] using hp i
    obtain ⟨σ,_,hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (pathLength q)
    let k := σ.symm u
    have hk : σ k = u := σ.apply_symm_apply _
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (show σ.symm v ≠ k from σ.symm.injective.ne (Ne.symm hne))
    have hrest (i) (hi : i ≠ k) : q (σ i) = p (σ i) :=
      Function.update_of_ne (by rw [← hk]; exact σ.injective.ne hi) _ _
    have hself : q (σ k) = z := by simp [q,hk]
    have hlt := remove (q ∘ σ) k (by
      intro i hi l hl'
      simp only [Function.comp_apply, hrest i hi, hrest l hl', hself]
      exact hstrict _ _)
    have eq : (q ∘ σ) ∘ k.succAbove = p ∘ σ ∘ k.succAbove :=
      funext fun i => hrest _ (Fin.succAbove_ne _ _)
    rw [eq] at hlt
    have hm := hmax q hq
    unfold shortestLength at hm
    rw [hσ] at hm
    exact (not_lt_of_ge hm) ((reinsert p σ k j (by rw [hk,hj,σ.apply_symm_apply]; exact huv)).trans_lt hlt)
