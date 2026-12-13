import OMAStatements.S_mo_359689
import Mathlib

-- Problem: mo-359689
-- Upstream: https://mathoverflow.net/questions/359689
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_359689.main := by
  have cycle :
    (∀ (k : Type) [Field k] (c : Fin 4 → kˣ),
      (∃ u : Fin 4 → (Polynomial k)ˣ,
        (u 0).1.eval 1 = (c 0 : k) * (u 1).1.eval 0 ∧
        (u 1).1.eval 1 = (c 1 : k) * (u 2).1.eval 0 ∧
        (u 2).1.eval 1 = (c 2 : k) * (u 3).1.eval 0 ∧
        (u 3).1.eval 1 = (c 3 : k) * (u 0).1.eval 0) ↔
      c 0 * c 1 * c 2 * c 3 = 1) := by
    intro k _ c
    constructor
    · rintro ⟨u, h₀, h₁, h₂, h₃⟩
      have constant (i : Fin 4) : (u i).val.eval 1 = (u i).val.eval 0 := by
        obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (u i).isUnit
        rw [← hr, eval_C, eval_C]
      simp only [constant] at h₀ h₁ h₂ h₃
      have hn : (u 0).val.eval 0 ≠ 0 :=
        ((u 0).isUnit.map (evalRingHom (0 : k))).ne_zero
      apply Units.ext
      apply mul_right_cancel₀ hn
      simp only [Units.val_mul, Units.val_one, one_mul, mul_assoc]
      rw [← h₃, ← h₂, ← h₁, ← h₀]
    · intro h
      let liftC : kˣ →* (Polynomial k)ˣ := Units.map C.toMonoidHom
      refine ⟨![liftC 1, liftC (c 1 * c 2 * c 3), liftC (c 2 * c 3), liftC (c 3)], ?_⟩
      have hc := congrArg (fun x : kˣ => x.val) h
      simp only [Units.val_mul, Units.val_one, mul_assoc] at hc
      simp [liftC, mul_assoc, hc]
  refine ⟨cycle, ![-1, 1, 1, 1], ?_⟩
  rw [cycle]
  intro h
  change (-1 : ℚˣ) * 1 * 1 * 1 = 1 at h
  have hc := congrArg (fun x : ℚˣ => x.val) h
  norm_num at hc
