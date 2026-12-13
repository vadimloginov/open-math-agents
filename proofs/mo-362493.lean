import OMAStatements.S_mo_362493
import Mathlib

-- Problem: mo-362493
-- Upstream: https://mathoverflow.net/questions/362493
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_362493
open OMA.S_mo_362493
abbrev X := lp (fun _ : ℕ => ℝ) 1
abbrev Y := lp (fun _ : ℕ => ℝ) 2

lemma left (x : ℝ) : mazurInv (mazurMap x) = x := by
  unfold mazurInv mazurMap
  split
  · rename_i h
    simp [abs_of_nonneg h, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h]
  · rename_i h
    simp [abs_of_neg (lt_of_not_ge h), abs_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_self_sqrt (neg_nonneg.mpr (le_of_not_ge h))]

lemma lower (a b : ℝ) : (a-b)^2 ≤ 2 * |mazurInv a - mazurInv b| := by
  suffices ∀ x y : ℝ, y ≤ x → (x-y)^2 ≤ 2 * |mazurInv x - mazurInv y| by
    rcases le_total b a with h|h
    · exact this a b h
    · rw [abs_sub_comm, ← neg_sub b a, neg_sq]
      exact this b a h
  intro x y h
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
  unfold mazurInv
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg (hy.trans h), abs_of_nonneg hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hy]
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr hx)]
  rw [abs_of_nonneg hx, abs_of_nonpos hy]
  nlinarith [sq_nonneg (x+y)]

lemma one (f : X) : HasSum (fun i => |f i|) ‖f‖ := by
  simpa [Real.norm_eq_abs] using lp.hasSum_norm (by simp) f

lemma two (f : Y) : HasSum (fun i => (f i)^2) (‖f‖^2) := by
  simpa [Real.norm_eq_abs, Real.rpow_two] using lp.hasSum_norm (by norm_num) f

noncomputable def F (f : X) : Y := by
  refine ⟨fun i => mazurMap (f i), memℓp_gen ?_⟩
  apply (one f).summable.congr
  intro i
  simp [Real.norm_eq_abs, mazurMap, Real.sq_sqrt, abs_nonneg,
    apply_ite (fun x : ℝ => x ^ 2)]

def G (f : Y) : X := by
  refine ⟨fun i => mazurInv (f i), memℓp_gen ?_⟩
  apply (two f).summable.congr
  intro i
  simp [Real.norm_eq_abs, mazurInv, ← sq]

lemma upper (a b : ℝ) :
    |mazurInv a - mazurInv b| ≤ |a-b| * |a| + |a-b| * |b| := by
  have h : abs (|a| - |b|) ≤ |a-b| := by
    exact abs_le.mpr ⟨by linarith [abs_sub_abs_le_abs_sub b a, abs_sub_comm a b],
      abs_sub_abs_le_abs_sub a b⟩
  rw [show mazurInv a - mazurInv b = (a-b)*|a| + (|a|-|b|)*b by unfold mazurInv; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (abs_nonneg _))

lemma cf : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Continuous (fun y : X => Real.sqrt (2 * ‖y-x‖)) := by fun_prop
  apply squeeze_zero (fun y => norm_nonneg _) _ (show Filter.Tendsto _ (nhds x) (nhds 0) by
    simpa only [sub_self, norm_zero, mul_zero, Real.sqrt_zero] using h.continuousAt (x := x) |>.tendsto)
  intro y
  apply Real.le_sqrt_of_sq_le
  refine hasSum_le ?_ (two (F y - F x)) ((one (y-x)).mul_left 2)
  intro i
  simp only [lp.coeFn_sub, Pi.sub_apply]
  simpa only [left] using! lower (mazurMap (y i)) (mazurMap (x i))

lemma cg : Continuous G := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Continuous (fun y : Y => ‖y-x‖ * ‖y‖ + ‖y-x‖ * ‖x‖) := by fun_prop
  have ht := h.continuousAt (x := x) |>.tendsto
  simp only [sub_self, norm_zero, zero_mul, add_zero] at ht
  refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) ht
  have bound (z : Y) := lp.tsum_mul_le_mul_norm
    (by simpa using Real.HolderConjugate.two_two) (y-x) z
  exact le_trans (hasSum_le (fun i => by
    simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    exact upper (y i) (x i)) (one (G y - G x))
      ((bound y).1.hasSum.add (bound x).1.hasSum)) (add_le_add (bound y).2 (bound x).2)

end OMA.Aux_mo_362493

open OMA.Aux_mo_362493 OMA.S_mo_362493 in
theorem OMA.solution : type_of% @OMA.S_mo_362493.main := by
  have l : Function.LeftInverse G F := fun f => lp.ext (funext fun i => left (f i))
  have r : Function.RightInverse G F := by
    intro g
    apply lp.ext
    funext i
    have h := lower (mazurMap (mazurInv (g i))) (g i)
    rw [left, sub_self, abs_zero] at h
    change mazurMap (mazurInv (g i)) = g i
    nlinarith
  exact ⟨⟨⟨F, G, l, r⟩, cf, cg⟩, fun _ _ => rfl, fun _ _ => rfl⟩
