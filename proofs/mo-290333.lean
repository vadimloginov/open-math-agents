import OMAStatements.S_mo_290333
import Mathlib

-- Problem: mo-290333
-- Upstream: https://mathoverflow.net/questions/290333
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_290333.main := by
  intro k inst mulL actL d aug HomL
  have exactness (x : k × k) : x.1 = 0 ↔ ∃ y, d y = x := by
    constructor
    · intro h
      exact ⟨(x.2, 0), Prod.ext h.symm rfl⟩
    · rintro ⟨y, rfl⟩
      rfl
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, exactness, fun v => ⟨(v, 0), rfl⟩, ?_, ?_⟩
  · intro x
    rw [← exactness]
    simp [d]
  · intro f x
    simpa [mulL, actL, d] using f.property.2 (0, 1) x
  · intro phi
    constructor
    · intro p q h
      apply Polynomial.ext
      intro n
      simpa [phi] using congrArg (fun g : ℕ → HomL => (g n).val (1, 0)) h
    · intro hs
      obtain ⟨p, hp⟩ := hs (fun _ => ⟨aug, fun _ _ => rfl, fun _ _ => rfl⟩)
      have h := congrArg (fun g : ℕ → HomL => (g (p.natDegree + 1)).val (1, 0)) hp
      simp [phi, aug] at h
