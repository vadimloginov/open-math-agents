import OMAStatements.S_mo_286864
import Mathlib

-- Problem: mo-286864
-- Upstream: https://mathoverflow.net/questions/286864
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_286864 in
theorem OMA.solution : type_of% @OMA.S_mo_286864.main := by
  have mz : ∀ (A : F2Alg) (x : A.carrier), A.mul x A.zero = A.zero := by
    intro A x
    have h := A.left_distrib x A.zero A.zero
    rw [A.zero_add, A.add_self] at h
    exact h
  have zm : ∀ (A : F2Alg) (x : A.carrier), A.mul A.zero x = A.zero := by
    intro A x; rw [A.mul_comm]; exact mz A x
  refine ⟨?_, ?_, ?_⟩
  · intro A g
    have h1 := g.mul (gen A) (gen A)
    have h2 : times A (gen A) (gen A) = (A.zero, A.zero) := by
      simp only [times, gen, zm, mz, A.add_self]
    rw [h2, g.scalar] at h1
    have := congrArg Prod.fst h1
    simp only [times] at this
    exact this.symm
  · intro A B u g h hx
    have := congrArg Prod.fst (hx (gen A))
    simpa [gen, u.zero, u.one, entry] using this.symm
  · let F : D dualF2Alg → D dualF2Alg := fun x =>
      (dualF2Alg.add x.1 (dualF2Alg.mul dualEps x.2), x.2)
    refine ⟨⟨F, F, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · rintro ⟨a, b⟩
      cases a <;> cases b <;> rfl
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> cases a' <;> cases b' <;> cases c' <;> cases d' <;> rfl
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> cases a' <;> cases b' <;> cases c' <;> cases d' <;> rfl
    · intro h
      have := congrArg DualF2.c1 h
      exact absurd this (by decide)
