import OMAStatements.S_mo_201269
import Mathlib

-- Problem: mo-201269
-- Upstream: https://mathoverflow.net/questions/201269
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_201269
open OMA.S_mo_201269
open scoped ComplexConjugate

lemma coord (x y : ZMod 3) :
    (∑ g : ZMod 3, omega3 ^ (g*x).val * conj (omega3 ^ (g*y).val)) =
      if x = y then 3 else 0 := by
  have hp : IsPrimitiveRoot omega3 3 := by
    simpa [omega3] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hs := hp.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at hs
  have hn : ‖omega3‖ = 1 := by simp [omega3, Complex.norm_exp]
  have hc : conj omega3 = omega3 ^ 2 := by
    apply mul_left_cancel₀ (show omega3 ≠ 0 from by simp [omega3])
    rw [Complex.mul_conj, ← Complex.sq_norm, hn, ← pow_succ', hp.pow_eq_one]
    norm_num
  rw [← (ZMod.finEquiv 3).toEquiv.sum_comp, Fin.sum_univ_three]
  have v (a b : ZMod 3) : (a*b).val = a.val * b.val % 3 := rfl
  have e (i : Fin 3) : ((ZMod.finEquiv 3).toEquiv i).val = i.val := rfl
  simp only [map_pow, hc, v, e]
  fin_cases x <;> fin_cases y <;>
    norm_num [ZMod.val] <;> grind only

lemma orth {n : ℕ} (x y : Fin n → ZMod 3) :
    (∑ g, charF3 g x * conj (charF3 g y)) = if x = y then (3 : ℂ)^n else 0 := by
  simp only [charF3, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (g : ZMod 3) =>
    omega3 ^ (g*x i).val * conj (omega3 ^ (g*y i).val))]
  simp only [coord, Finset.prod_ite_zero]
  simp [funext_iff]

end OMA.Aux_mo_201269

open OMA.S_mo_201269 OMA.Aux_mo_201269

theorem OMA.solution : type_of% @OMA.S_mo_201269.main := by
  intro n A c hA hc α
  have ha : 0 < α := by unfold α; positivity
  have raw : (∑ g, ‖∑ x ∈ A, charF3 g x‖ ^ 2) = (A.card : ℝ) * 3^n := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := A), orth]
    simp
  have hp : (∑ g, ‖fHat A g‖ ^ 2) = α := by
    simp only [fHat, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 3^n by positivity), mul_pow, ← Finset.mul_sum, raw]
    unfold α
    field_simp
  refine ⟨hp, ?_⟩
  let D := Finset.univ.filter (fun g => c * α ^ 2 ≤ ‖fHat A g‖)
  have bound : (D.card : ℝ) * (c * α ^ 2)^2 ≤ α := calc
    _ = ∑ _g ∈ D, (c * α ^ 2)^2 := by simp
    _ ≤ ∑ g ∈ D, ‖fHat A g‖ ^ 2 := by
      exact Finset.sum_le_sum fun g hg =>
        pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hg).2 2
    _ ≤ ∑ g, ‖fHat A g‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = α := hp
  change (D.card : ℝ) ≤ _
  field_simp
  apply le_of_mul_le_mul_right _ ha
  convert bound using 1 <;> first | rfl | ring
