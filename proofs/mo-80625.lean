import OMAStatements.S_mo_80625
import Mathlib

-- Problem: mo-80625
-- Upstream: https://mathoverflow.net/questions/80625
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_80625

open OMA.S_mo_80625
open scoped ContDiff

lemma ground (x : ℝ) : H psi0 x = (1 / 2) * psi0 x := by
  have d (y : ℝ) : HasDerivAt psi0 (psi0 y * (-(2 * y) / 4)) y := by
    unfold psi0
    simpa using ((((hasDerivAt_id' y).pow 2).neg.div_const 4).exp)
  have e : deriv psi0 = fun y => psi0 y * (-(2 * y) / 4) :=
    funext fun y => (d y).deriv
  unfold H
  erw [e, ((d x).mul (((hasDerivAt_id' x).const_mul 2).neg.div_const 4)).deriv]
  simp only [Pi.neg_apply]
  ring

lemma comm (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x : ℝ) :
    H (A f) x - A (H f) x = A f x := by
  have h₁ : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have h₂ : ContDiff ℝ 1 (deriv (deriv f)) := h₁.deriv'
  have d (y : ℝ) := (hf.differentiable (by norm_num) y).hasDerivAt
  have d₁ (y : ℝ) := (h₁.differentiable (by norm_num) y).hasDerivAt
  have d₂ := (h₂.differentiable (by norm_num) x).hasDerivAt
  have e : deriv (A f) = fun y => 1 / 2 * f y + y / 2 * deriv f y - deriv (deriv f) y :=
    funext fun y => ((((hasDerivAt_id' y).div_const 2).mul (d y)).sub (d₁ y)).deriv
  have ea := ((((d x).const_mul (1 / 2 : ℝ)).add
    (((hasDerivAt_id' x).div_const 2).mul (d₁ x))).sub d₂).deriv
  have eh : deriv (H f) x = _ :=
    (d₂.neg.add ((((hasDerivAt_id' x).pow 2).div_const 4).mul (d x))).deriv
  change -deriv (deriv (A f)) x + x ^ 2 / 4 * A f x -
    (x / 2 * H f x - deriv (H f) x) = A f x
  erw [e, ea, eh]
  unfold H A
  norm_num [Pi.pow_apply]
  ring

lemma smooth (n : ℕ) : ContDiff ℝ ∞ (A^[n] psi0) := by
  induction n with
  | zero =>
    change ContDiff ℝ ∞ psi0
    unfold psi0
    fun_prop
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hd : ContDiff ℝ ∞ (deriv (A^[n] psi0)) := ContDiff.deriv' (by simpa using ih)
    exact ContDiff.sub (ContDiff.mul (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x / 2)) ih) hd

lemma eigen (n : ℕ) (x : ℝ) :
    H (A^[n] psi0) x = ((n : ℝ) + 1 / 2) * (A^[n] psi0) x := by
  induction n generalizing x with
  | zero => simpa using ground x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    let f := A^[n] psi0
    have hf := smooth n
    have h := comm f (hf.of_le (by exact WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤ ⊤ from le_top))) x
    have eq : H f = fun y => ((n : ℝ) + 1 / 2) * f y := funext ih
    rw [eq] at h
    have d := (hf.differentiable (by simp) x).hasDerivAt
    change H (A f) x = _ * A f x
    rw [sub_eq_iff_eq_add.mp h]
    unfold A
    rw [(d.const_mul ((n : ℝ) + 1 / 2)).deriv]
    ring

end OMA.Aux_mo_80625

theorem OMA.solution : type_of% @OMA.S_mo_80625.main := by
  exact ⟨OMA.Aux_mo_80625.ground, OMA.Aux_mo_80625.comm, OMA.Aux_mo_80625.eigen⟩
