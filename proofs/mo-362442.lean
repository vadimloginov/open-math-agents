import OMAStatements.S_mo_362442
import Mathlib

-- Problem: mo-362442
-- Upstream: https://mathoverflow.net/questions/362442
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_362442.main := by
  intro R A B _ _ _ _ _ _ _ g ψ hl hr φ
  have gen (x : A) : MulOpposite.op x • φ 1 = φ x := by
    rw [← φ.map_smul]
    change φ (1 * x) = φ x
    rw [one_mul]
  let t := ψ (φ 1)
  have ht (x : A) : ψ (φ x) = t * x := by
    exact (congrArg ψ (gen x)).symm.trans (hr x (φ 1))
  have inj : Function.Injective (fun x : A => t * x) := by
    intro x y h
    apply φ.injective
    apply ψ.injective
    rw [ht, ht]
    exact h
  let v := φ.symm (ψ.symm 1)
  have tv : t * v = 1 := by rw [← ht]; simp [v]
  have vt : v * t = 1 := by
    apply inj
    change t * (v * t) = t * 1
    rw [← mul_assoc, tv, one_mul, mul_one]
  let u : Aˣ := ⟨t, v, tv, vt⟩
  let e : A ≃ₐ[R] A :=
    { toFun := fun x => v * x * t
      invFun := fun x => t * x * v
      left_inv := by
        intro x
        dsimp only
        rw [← mul_assoc t, ← mul_assoc t, tv, one_mul, mul_assoc, tv, mul_one]
      right_inv := by
        intro x
        dsimp only
        rw [← mul_assoc v, ← mul_assoc v, vt, one_mul, mul_assoc, vt, mul_one]
      map_add' := by intros; rw [mul_add, add_mul]
      map_mul' := by
        intro x y
        simp only [mul_assoc, show ∀ z, t * (v * z) = z from
          fun z => by rw [← mul_assoc, tv, one_mul]]
      commutes' := by
        intro r
        rw [← Algebra.commutes r v, mul_assoc, vt, mul_one] }
  let f := g.trans e
  have hf (a : A) : t * f a = g a * t := by
    change t * (v * g a * t) = _
    rw [← mul_assoc, ← mul_assoc, tv, one_mul]
  refine ⟨f, ?_, ⟨u, fun _ => rfl⟩, ?_, ?_⟩
  · intro a
    apply φ.injective
    rw [φ.apply_symm_apply]
    apply ψ.injective
    rw [ht, hf, hl]
  · intro a x c
    apply ψ.injective
    rw [ht, hl, hr, ht, ← mul_assoc t, ← mul_assoc t, hf]
    simp only [mul_assoc]
  · intro y
    exact ⟨φ.symm y, (gen _).trans (φ.apply_symm_apply y)⟩
