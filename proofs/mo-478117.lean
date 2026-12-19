import OMAStatements.S_mo_478117
import Mathlib

-- Problem: mo-478117
-- Upstream: https://mathoverflow.net/questions/478117
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_478117.main := by
  intro A B C D _ _ _ _ f g h tA tB tC tD lA lB lC itC itD gf hg hf hgt hh
  have key : ∀ x y, (g x + tC y = 0 ∧ (h + lC) y = 0) →
      ((∃ a b, x = f a + tB b ∧ y = -(g + lB) b) ↔ ∃ a, x - f a ∈ tB.range) := by
    intro x y hxy
    obtain ⟨h1, _⟩ := hxy
    constructor
    · rintro ⟨a, b, rfl, -⟩
      exact ⟨a, b, by abel⟩
    · rintro ⟨a, b, hb⟩
      have hx : x = f a + tB b := by rw [hb]; abel
      refine ⟨a, b, hx, ?_⟩
      rw [hx, map_add, gf, zero_add, hgt, ← map_add, ← map_zero tC] at h1
      have := itC h1
      simp only [AddMonoidHom.add_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have e := gf (tA a)
    rw [hf, hgt, ← map_zero tC] at e
    simpa using itC e
  · intro b
    have e := hg (tB b)
    rw [hgt, hh, ← map_zero tD] at e
    simpa using itD e
  · intro a; exact ⟨_, (hf a).symm⟩
  · intro b; exact ⟨_, (hgt b).symm⟩
  · intro x
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨-c, ⟨by rw [map_neg, hc]; abel, ?_⟩, ?_⟩
      · have e := hg x
        rw [← hc, hh, ← map_zero tD] at e
        have := itD e
        simp only [AddMonoidHom.add_apply, map_neg]
        rw [this, neg_zero]
      · rintro y ⟨hy, -⟩
        apply itC
        rw [map_neg, hc]
        exact eq_neg_of_add_eq_zero_right hy
    · rintro ⟨y, ⟨hy, -⟩, -⟩
      exact ⟨-y, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hy).symm⟩
  · intro x y hc
    exact key x y hc
  · intro x y x' y' h1 h2
    apply key
    refine ⟨?_, ?_⟩
    · rw [map_sub, map_sub]
      calc g x - g x' + (tC y - tC y') = (g x + tC y) - (g x' + tC y') := by abel
        _ = 0 := by rw [h1.1, h2.1, sub_zero]
    · rw [map_sub, h1.2, h2.2, sub_zero]
