import OMAStatements.S_mo_223752
import Mathlib

-- Problem: mo-223752
-- Upstream: https://mathoverflow.net/questions/223752
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_223752.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b c d p q r s h
    have e : OMA.S_mo_223752.tameExp a b c d p q r s = (b * c - a * d) * (p * s - q * r) := by
      unfold OMA.S_mo_223752.tameExp; grind
    rw [e, h, Int.mul_one]
  · intro m c d h; apply h; unfold OMA.S_mo_223752.tameExp; simp
  · intro m a b h; apply h; unfold OMA.S_mo_223752.tameExp; simp
  · intro m p q r s hm h hd
    have e : OMA.S_mo_223752.tameExp 1 0 0 1 p q r s = -(p * s - q * r) := by
      unfold OMA.S_mo_223752.tameExp; grind
    rw [e, h] at hd
    have h1 := Int.le_of_dvd (by decide) (Int.dvd_neg.mp hd)
    simp at h1; omega
  · intro m a b c d p q r s h hd hr
    apply hr
    have e : OMA.S_mo_223752.tameExp a b c d p q r s = (b * c - a * d) * (p * s - q * r) := by
      unfold OMA.S_mo_223752.tameExp; grind
    rw [e, h, Int.mul_one]
    have : b * c - a * d = -(a * d - b * c) := by omega
    rw [this]; exact Int.dvd_neg.mpr hd
  · refine ⟨?_, by decide, fun D => by cases D <;> decide, by decide, by decide,
      fun D => by cases D <;> decide, fun D => by cases D <;> decide, ⟨rfl, by decide⟩⟩
    intro h hd
    obtain ⟨x, y, z, l, c⟩ := h
    simp only [OMA.S_mo_223752.RatFun5.deg] at hd
    simp only [OMA.S_mo_223752.cremonaPullbackFun, OMA.S_mo_223752.RatFun5.deg,
      OMA.S_mo_223752.RatFun5.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by first | omega | rfl | trivial, by first | omega | rfl | trivial⟩
