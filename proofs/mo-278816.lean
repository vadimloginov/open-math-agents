import OMAStatements.S_mo_278816
import Mathlib

-- Problem: mo-278816
-- Upstream: https://mathoverflow.net/questions/278816
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ hd
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      exact ⟨fun h => (hd x y h).symm, by rintro (rfl | rfl) <;> simp⟩
    · simp [and_comm]
    · intro t s h
      refine ⟨fun p => (p.1, p.2 * s), fun p => (p.1, p.2 * t), ?_, ?_, ?_, ?_⟩
      · intro p hp
        simpa [← mul_assoc, hp] using h
      · intro q hq
        simp [← mul_assoc, hq]
      · intro p _
        simp [mul_assoc, mul_comm s t, h]
      · intro q _
        simp [mul_assoc, h]
  · intro K _
    simp [Prod.forall, Prod.exists, eq_comm]
  · intro R V _ _ _ N A B _ ha hb hi hs
    constructor
    · intro w
      exact ⟨hs w, by rintro ⟨v, rfl⟩; exact ha v⟩
    · intro v
      exact ⟨hb v, fun h => by simpa using hi v 0 (h.trans (map_zero N).symm)⟩
  · intro K _ h2 h3 Gr H F E addGr subGr smulGr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      simp [subGr, H, E, smulGr, two_mul]
    · intro v
      simp [subGr, H, F, smulGr, two_mul, sub_eq_add_neg]
    · intro v
      simp [subGr, E, F, H]
    · intro v
      simp [addGr, H, F, E]
    intro L ha hm hh hf
    have pos (x : K) : L (x, (0, 0), 0) = (0, (0, 0), 0) := by
      have h := hh (x, (0, 0), 0)
      simp [subGr, H, smulGr] at h
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨h2 _ h.1.symm, ⟨⟨h3 _ ?_, h3 _ ?_⟩, ?_⟩⟩
      · linear_combination -h.2.1.1
      · linear_combination -h.2.1.2
      · apply h2
        apply h2
        linear_combination -h.2.2
    have neg (z : K) : L (0, (0, 0), z) = (z, (0, 0), 0) := by
      simpa [subGr, F, H, pos] using hf (z, (0, 0), 0)
    have mid (u : K × K) : L (0, u, 0) = (0, (0, 0), 0) := by
      have h := hh (0, u, 0)
      simp [subGr, H, smulGr, pos] at h
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨?_, ⟨⟨h2 _ h.2.1.1.symm, h2 _ h.2.1.2.symm⟩, h3 _ ?_⟩⟩
      · linear_combination -h.1
      · linear_combination -h.2.2
    rintro ⟨x, u, z⟩
    have decomp : (x, u, z) = addGr (x, (0, 0), 0) (addGr (0, u, 0) (0, (0, 0), z)) := by
      simp [addGr]
    rw [decomp, ha, ha, pos, mid, neg]
    simp [addGr, E]
