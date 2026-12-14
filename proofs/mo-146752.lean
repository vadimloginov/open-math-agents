import OMAStatements.S_mo_146752
import Mathlib

-- Problem: mo-146752
-- Upstream: https://mathoverflow.net/questions/146752
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_146752
open OMA.S_mo_146752 TopologicalSpace Filter
open scoped Distributions Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Compacts E}

def dil (f : 𝓓_{K}(E, ℝ)) (r : ℝ) (_hr : 1 ≤ r)
    (hk : ∀ x : E, r • x ∈ K → x ∈ K) : 𝓓_{K}(E, ℝ) :=
  ⟨fun x => f (r • x), f.contDiff.comp (contDiff_const.smul contDiff_id),
    fun x hx => f.zero_on_compl (fun h => hx (hk x h))⟩

lemma dil_le (f : 𝓓_{K}(E, ℝ)) (r : ℝ) (hr : 1 ≤ r)
    (hk : ∀ x : E, r • x ∈ K → x ∈ K) (i : ℕ) :
    N[ℝ]_{K, i} (dil f r hr hk) ≤ r^i * N[ℝ]_{K, i} f := by
  have hr0 : 0 ≤ r := by linarith
  have hp := apply_nonneg (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K i) f
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (by positivity) i _).2
  intro x _
  let g := r • ContinuousLinearMap.id ℝ E
  change ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ _
  rw [g.iteratedFDeriv_comp_right f.contDiff x (by exact_mod_cast le_top)]
  let A := iteratedFDeriv ℝ i f (g x)
  have he : (A.compContinuousLinearMap fun _ => g) = r^i • A := by
    ext v
    simpa [g] using A.map_smul_univ (fun _ => r) v
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg hr0 i)]
  exact mul_le_mul_of_nonneg_left
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ) (by positivity)

lemma growth (f : 𝓓_{K}(E, ℝ)) (hk : ∀ r : ℝ, 1 ≤ r → ∀ x : E, r • x ∈ K → x ∈ K)
    (L : 𝓓_{K}(E, ℝ) →L[ℝ] ℝ) :
    ∃ m : ℕ, ∀ (r : ℝ) (hr : 1 ≤ r), ‖L (dil f r hr (hk r hr))‖ ≤ m * r^m := by
  let p := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K)
    ((normSeminorm ℝ ℝ).comp L.toLinearMap) L.continuous.norm
  let A := (s.sup p) f
  have ha : 0 ≤ A := apply_nonneg _ _
  obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) * A)
  let m := max n (s.sup id)
  refine ⟨m, fun r hr => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  refine (Seminorm.le_def.mp hC (dil f r hr (hk r hr))).trans ?_
  change (C : ℝ) * (s.sup p) _ ≤ _
  calc
    _ ≤ (C : ℝ) * (r^m * A) := by
      apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
      apply Seminorm.finset_sup_apply_le (by positivity)
      intro i hi
      exact (dil_le f r hr _ i).trans (mul_le_mul
        (pow_le_pow_right₀ hr ((Finset.le_sup (f := id) hi).trans (le_max_right n _)))
        (Seminorm.le_finset_sup_apply hi) (apply_nonneg _ _) (by positivity))
    _ = (C : ℝ) * A * r^m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hn.le.trans (Nat.cast_le.mpr (le_max_left _ _))) (by positivity)

lemma jet (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (m : ℕ) :
    ∃ S : SchwartzMap E ℝ →L[ℝ] ℝ, ∀ (f : SchwartzMap E ℝ) (a r : ℝ),
      ⇑f =ᶠ[𝓝 0] (fun x => a * Real.exp (r * l x)) → S f = a * r^m := by
  induction m with
  | zero =>
    refine ⟨(BoundedContinuousFunction.evalCLM ℝ 0).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ E ℝ), fun f a r h => ?_⟩
    change f 0 = _
    simp [h.eq_of_nhds]
  | succ m ih =>
    obtain ⟨S, hS⟩ := ih
    let D := (SchwartzMap.evalCLM ℝ E ℝ v).comp (SchwartzMap.fderivCLM ℝ E ℝ)
    refine ⟨S.comp D, fun f a r h => ?_⟩
    change S (D f) = _
    rw [hS (D f) (a*r) r, pow_succ]
    · ring
    filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
    change fderiv ℝ (⇑f) x v = _
    rw [hx, (((l.hasFDerivAt (x := x)).const_mul r).exp.const_mul a).fderiv]
    simp [hv]
    ring


lemma impossible (u : ∀ r : ℝ, 1 ≤ r → E)
    (hg : ∀ T : E →L[ℝ] ℝ, ∃ m : ℕ, ∀ r hr, ‖T (u r hr)‖ ≤ (m : ℝ) * r^m)
    (hj : ∀ m : ℕ, ∃ T : E →L[ℝ] ℝ, ∀ r hr, T (u r hr) = r^m) : False := by
  let F (m : ℕ) := {T : E →L[ℝ] ℝ | ∀ r hr, ‖T (u r hr)‖ ≤ (m : ℝ) * r^m}
  have hc : ∀ m, IsClosed (F m) := by
    intro m
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun hr =>
      isClosed_le (continuous_id.clm_apply continuous_const).norm continuous_const
  have hu : ⋃ m, F m = Set.univ :=
    Set.eq_univ_of_forall fun T => Set.mem_iUnion.mpr (hg T)
  obtain ⟨m, A, ha⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨T, ht⟩ := hj (m+1)
  have he : ∀ᶠ t : ℝ in 𝓝 0, A + t • T ∈ F m :=
    (show Continuous (fun t : ℝ => A + t • T) by fun_prop).continuousAt
      (by simpa using mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨t, hB, ht0⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hp : 0 < t := ht0
  let r := 1 + 2 * (m : ℝ) / t
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hA : A ∈ F m := interior_subset ha
  have h := (sub_le_sub (le_abs_self _ |>.trans (hB r hr))
    (neg_le_of_abs_le (hA r hr)))
  rw [add_apply, smul_apply, smul_eq_mul, ht,
    pow_succ] at h
  have hr0 : 0 < r := by linarith
  have heq : t * r = t + 2 * m := by
    unfold r
    field_simp
  have hh : 2 * (m : ℝ) * r^m < t * r * r^m :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

end
end OMA.Aux_mo_146752

open OMA.S_mo_146752 OMA.Aux_mo_146752 TopologicalSpace
open scoped Distributions Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146752.main) := by
  rintro ⟨d, hd, B, h⟩
  let := B.normed
  let := B.scalars
  obtain ⟨hc, hs, _⟩ := h
  let K : Compacts (Ambient d) := ⟨Metric.closedBall 0 2, isCompact_closedBall _ _⟩
  let b : ContDiffBump (0 : Ambient d) := ⟨1, 2, by norm_num, by norm_num⟩
  let l : Ambient d →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, hd⟩
  let f : 𝓓_{K}(Ambient d, ℝ) :=
    ⟨fun x => b x * Real.exp (l x), b.contDiff.mul l.contDiff.exp, by
      intro x hx
      have hn : ¬ dist x 0 ≤ 2 := hx
      change b x * Real.exp (l x) = 0
      rw [b.zero_of_le_dist (le_of_not_ge hn), zero_mul]
      ⟩
  have hk : ∀ r : ℝ, 1 ≤ r → ∀ x : Ambient d, r • x ∈ K → x ∈ K := by
    intro r hr x hx
    change dist (r • x) 0 ≤ 2 at hx
    change dist x 0 ≤ 2
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r)] at hx
    rw [dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg x) hr).trans hx
  let J : 𝓓_{K}(Ambient d, ℝ) →L[ℝ] Test d :=
    TestFunction.ofSupportedInCLM ℝ (Set.subset_univ _)
  apply impossible (fun r hr => B.includeTest (J (dil f r hr (hk r hr))))
  · intro T
    let L : Test d →L[ℝ] ℝ := ⟨T.toLinearMap.comp B.includeTest, hc T⟩
    exact growth f hk (L.comp J)
  · intro m
    obtain ⟨S, hS⟩ := jet l (fun _ => 1) rfl m
    obtain ⟨T, ht⟩ := hs S
    refine ⟨T, fun r hr => ?_⟩
    rw [ht, hS _ 1 r, one_mul]
    have he : Filter.Tendsto (fun x : Ambient d => r • x) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun x : Ambient d => r • x) by fun_prop).tendsto 0
    filter_upwards [he.eventually b.eventuallyEq_one] with x hx
    change b (r • x) * Real.exp (l (r • x)) = _
    change b (r • x) = 1 at hx
    rw [hx, map_smul, smul_eq_mul]


