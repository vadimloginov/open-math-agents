import OMAStatements.S_mo_132419
import Mathlib

-- Problem: mo-132419
-- Upstream: https://mathoverflow.net/questions/132419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold ContDiff
open Set Topology


namespace OMA.Aux_mo_132419

open Filter

abbrev V (n : ℕ) := Fin n → ℂ

noncomputable def f (x : V 2) : V 5 :=
  ![x 0 * x 1, Complex.cos (x 0), Complex.cos (x 1),
    x 0 * Complex.cos (x 1), x 1 * Complex.cos (x 0)]

lemma diff : Differentiable ℂ f := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [f] <;> fun_prop

lemma proper : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨diff.continuous, ?_⟩
  intro K hK
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hK.isClosed.preimage diff.continuous, ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  have hc : ∀ᶠ z : ℂ in 𝓝 0, (1 : ℝ) / 2 < ‖Complex.cos z‖ :=
    (Complex.continuous_cos.norm.continuousAt).eventually
      (lt_mem_nhds (by simp; norm_num))
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp hc
  have bound (a b : ℂ) (hp : ‖a * b‖ ≤ R) (hq : ‖a * Complex.cos b‖ ≤ R) :
      ‖a‖ ≤ max (R / δ) (2 * R) := by
    rw [norm_mul] at hp hq
    by_cases h : ‖b‖ < δ
    · have ht := hδ (y := b) (by rwa [dist_zero_right])
      exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_left ht.le (norm_nonneg a)])
    · exact le_max_of_le_left ((le_div_iff₀ hd).mpr
        ((mul_le_mul_of_nonneg_left (le_of_not_gt h) (norm_nonneg a)).trans hp))
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨max 0 (max (R / δ) (2 * R)), ?_⟩
  intro x hx
  have hy : ‖f x‖ ≤ R := by simpa [Metric.mem_closedBall] using hR (show f x ∈ K from hx)
  have hi (i : Fin 5) := (norm_le_pi_norm (f x) i).trans hy
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
  intro i
  apply le_max_of_le_right
  fin_cases i
  · exact bound (x 0) (x 1) (hi 0) (hi 3)
  · exact bound (x 1) (x 0) (by rw [mul_comm]; exact hi 0) (hi 4)

lemma finiteLevel (s : Set ℂ) (hs : IsCompact s) (c : ℂ)
    (h : ∀ z ∈ s, Complex.cos z = c) : s.Finite := by
  have ha : AnalyticOnNhd ℂ Complex.cos univ := fun _ _ => Complex.analyticAt_cos
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => c) univ := fun _ _ => analyticAt_const
  rcases ha.eqOn_or_eventually_ne_of_preconnected hb isPreconnected_univ with he | he
  · have h₀ : Complex.cos 0 = c := he (mem_univ 0)
    have h₁ : Complex.cos (Real.pi / 2) = c := he (mem_univ _)
    rw [Complex.cos_zero] at h₀
    rw [Complex.cos_pi_div_two] at h₁
    exact (one_ne_zero (h₀.trans h₁.symm)).elim
  · have ht := hs.finite_sdiff_of_mem_codiscreteWithin
      (show {z | Complex.cos z ≠ c} ∈ codiscreteWithin s from
        (codiscreteWithin_mono (subset_univ s)) he)
    exact ht.subset fun z hz => ⟨hz, fun hn => hn (h z hz)⟩

lemma fibers (y : V 5) : (f ⁻¹' {y}).Finite := by
  let t (i : Fin 2) := (fun x : V 2 => x i) '' (f ⁻¹' {y})
  have ht (i : Fin 2) : (t i).Finite := by
    refine finiteLevel _ ((proper.isCompact_preimage isCompact_singleton).image
      (continuous_apply i)) (y (![1, 2] i)) ?_
    rintro _ ⟨x, hx, rfl⟩
    change f x = y at hx
    rw [← hx]
    fin_cases i <;> rfl
  exact (Set.Finite.pi ht).subset fun x hx i _ => ⟨x, hx, rfl⟩

noncomputable def a (i : ℕ) : ℂ := 3 ^ i * (Real.pi / 2 : ℂ)

lemma zeros (i : ℕ) : Complex.cos (a i) = 0 := by
  induction i with
  | zero => simp [a]
  | succ i ih =>
    rw [show a (i+1) = 3 * a i by unfold a; ring, Complex.cos_three_mul, ih]
    norm_num

lemma inj : Function.Injective a := by
  intro i j h
  have hp : (Real.pi / 2 : ℂ) ≠ 0 := by exact_mod_cast (show Real.pi / 2 ≠ 0 by positivity)
  have he : (3 : ℂ) ^ i = 3 ^ j := mul_right_cancel₀ hp h
  apply (pow_right_strictMono₀ (show (1 : ℝ) < 3 by norm_num)).injective
  exact (Complex.ofReal_injective (show ((↑((3 : ℝ)^i)) : ℂ) = ↑((3 : ℝ)^j) by
    push_cast
    exact he))

lemma stein (n : ℕ) : OMA.S_mo_132419.IsStein (V n) (V n) := by
  refine ⟨n, id, .id, mdifferentiable_id, fun x => ?_⟩
  rw [mfderiv_id]
  exact fun _ _ h => h

end OMA.Aux_mo_132419

open OMA.Aux_mo_132419

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132419.main) := by
  intro H
  obtain ⟨N, hN⟩ := H (V 2) (V 5) (V 2) (V 5) (stein 2) (stein 5) f
    (mdifferentiable_iff_differentiable.mpr diff) proper fibers
  let g (i : ℕ) : V 2 := ![a i, a (N - i)]
  let y : V 5 := ![a N * a 0, 0, 0, 0, 0]
  have hg : Function.Injective g := fun _ _ h => inj (congrFun h 0)
  have hs : g '' Iic N ⊆ f ⁻¹' {y} := by
    rintro _ ⟨i, hi, rfl⟩
    change f (g i) = y
    have hm : a i * a (N-i) = a N * a 0 := by
      unfold a
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (mem_Iic.mp hi)]
      ring
    simp [f, g, y, zeros, hm]
  have hb := (ncard_le_ncard hs (fibers y)).trans (hN y)
  rw [ncard_image_of_injective _ hg, ncard_Iic_nat] at hb
  omega
