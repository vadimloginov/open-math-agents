import OMAStatements.S_mo_203543
import Mathlib

-- Problem: mo-203543
-- Upstream: https://mathoverflow.net/questions/203543
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_203543.main := by
  constructor
  · intro A _ _ u v hu hv huu hvv
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc v v, hvv, one_mul, huu]
    · rw [mul_assoc, ← mul_assoc u u, huu, one_mul, hvv]
    · rw [star_mul, hu, hv]
    · intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, mul_one, huu]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih]
        simp only [mul_assoc]
  · intro A B _ _ I
    constructor
    · intro g h e
      apply RingHom.ext
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact DFunLike.congr_fun (congrArg Subtype.val e) x
    · rintro ⟨f, hf⟩
      refine ⟨Ideal.Quotient.lift I f hf, Subtype.ext ?_⟩
      apply RingHom.ext
      intro x
      rfl
