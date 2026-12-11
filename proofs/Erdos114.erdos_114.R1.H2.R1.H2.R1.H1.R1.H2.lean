import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.AuxStep

open Polynomial MeasureTheory
open scoped ENNReal
noncomputable section

def imagPoly (p : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ p.support, monomial i (p.coeff i).im

lemma coeff_imagPoly (p : ℂ[X]) (i : ℕ) :
    (imagPoly p).coeff i = (p.coeff i).im := by
  classical
  simp only [imagPoly, finsetSum_coeff, coeff_monomial]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [hji]
    · exact fun hn => (hn hi).elim
  · rw [notMem_support_iff.mp hi]
    simp only [Complex.zero_im]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]

lemma imagPoly_degree_le (p : ℂ[X]) : (imagPoly p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coeff_imagPoly, coeff_eq_zero_of_natDegree_lt hi]

lemma imagPoly_eval (p : ℂ[X]) (x : ℝ) :
    (imagPoly p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' (n := p.natDegree + 1) (by have := imagPoly_degree_le p; omega),
      eval_eq_sum_range]
  simp only [coeff_imagPoly, Complex.im_sum, ← Complex.ofReal_pow, Complex.im_mul_ofReal]

lemma imagPoly_derivative (p : ℂ[X]) :
    derivative (imagPoly p) = imagPoly (derivative p) := by
  ext i
  simp [coeff_derivative, coeff_imagPoly, Complex.mul_im, Complex.add_im, Complex.add_re]

lemma imagPoly_iterate (p : ℂ[X]) (k : ℕ) :
    (derivative^[k]) (imagPoly p) = imagPoly ((derivative^[k]) p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, imagPoly_derivative]

lemma affine_iterate (F : ℂ[X]) (u v : ℂ) (k : ℕ) :
    (derivative^[k]) (F.comp (C u * X + C v)) =
      C (u ^ k) * ((derivative^[k]) F).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_C_mul,
      derivative_comp]
    simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, pow_succ, C_mul]
    ring

lemma iter_card (p : ℝ[X]) (k : ℕ) :
    p.roots.toFinset.card ≤ ((derivative^[k]) p).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := card_roots_toFinset_le_derivative ((derivative^[k]) p)
    omega

lemma encard_eq_roots (p : ℝ[X]) (hp : p ≠ 0) :
    ({x : ℝ | p.eval x = 0} : Set ℝ).encard = (p.roots.toFinset.card : ENat) := by
  have h : {x : ℝ | p.eval x = 0} = (p.roots.toFinset : Set ℝ) := by
    ext x
    simp [mem_roots hp, IsRoot]
  rw [h, Set.encard_coe_eq_coe_finsetCard]

lemma slice_card (p : ℝ[X]) (n k : ℕ) :
    ((n-k : ℕ) : ℝ≥0∞) - (({x : ℝ | ((derivative^[k]) p).eval x = 0} : Set ℝ).encard : ℝ≥0∞) ≤
      (n : ℝ≥0∞) - (({x : ℝ | p.eval x = 0} : Set ℝ).encard : ℝ≥0∞) := by
  by_cases h : (derivative^[k]) p = 0
  · simp [h]
  · have hp : p ≠ 0 := by
      intro hp
      apply h
      rw [hp]
      exact Function.iterate_fixed derivative_zero k
    rw [encard_eq_roots _ h, encard_eq_roots _ hp]
    have hc := iter_card p k
    have hn : n-k - ((derivative^[k]) p).roots.toFinset.card ≤ n - p.roots.toFinset.card := by omega
    exact_mod_cast hn

lemma affine_eval (F : ℂ[X]) (u : ℂ) (h x : ℝ) (k : ℕ) :
    ((derivative^[k]) (imagPoly (F.comp (C u * X + C (u * ((h : ℂ) * Complex.I)))))).eval x =
      (u ^ k * ((derivative^[k]) F).eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [imagPoly_iterate, affine_iterate, imagPoly_eval]
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_add]

lemma slice_scaled (F : ℂ[X]) (n k : ℕ) (hk : k ≤ n) (θ h : ℝ) :
    ((n-k : ℕ) : ℝ≥0∞) -
      (({x : ℝ | (Complex.exp (-(((0-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
        (C (n.descFactorial k : ℂ)⁻¹ * derivative^[k] F).eval
          (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)) ≤
    (n : ℝ≥0∞) -
      (({x : ℝ | (Complex.exp (-(((0-(0:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
        F.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)) := by
  let u := Complex.exp ((θ:ℂ)*Complex.I)
  let p := imagPoly (F.comp (C u * X + C (u * ((h : ℂ) * Complex.I))))
  have hphase : Complex.exp (-(((0-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) = u ^ k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hp : ∀ x : ℝ, p.eval x = (F.eval (u * ((x:ℂ)+(h:ℂ)*Complex.I))).im := by
    intro x
    simpa [p] using affine_eval F u h x 0
  have hdf : (n.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  have hleft :
      {x : ℝ | (Complex.exp (-(((0-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
        (C (n.descFactorial k : ℂ)⁻¹ * derivative^[k] F).eval
          (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0} =
      {x : ℝ | ((derivative^[k]) p).eval x = 0} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hphase]
    change (u ^ k * (C (n.descFactorial k : ℂ)⁻¹ * derivative^[k] F).eval
      (u * ((x:ℂ)+(h:ℂ)*Complex.I))).im = 0 ↔ _
    rw [eval_mul, eval_C, ← mul_left_comm, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.im_ofReal_mul, mul_eq_zero,
      or_iff_right (inv_ne_zero hdf), affine_eval]
  have hright :
      {x : ℝ | (Complex.exp (-(((0-(0:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
        F.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0} =
      {x : ℝ | p.eval x = 0} := by
    ext x
    simp [hp, u]
  rw [hleft, hright]
  exact slice_card p n k

end
end OMA.AuxStep

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H2
  dsimp only
  intro n k hk hkn F hF hd
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply lintegral_mono
  intro θ
  apply lintegral_mono
  intro h
  simpa only [Nat.cast_zero] using OMA.AuxStep.slice_scaled F n k (by omega) θ h
