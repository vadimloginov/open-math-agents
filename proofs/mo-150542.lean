import OMAStatements.S_mo_150542
import Mathlib

-- Problem: mo-150542
-- Upstream: https://mathoverflow.net/questions/150542
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_150542

namespace OMA.Aux_mo_150542

variable {R : Type*} [CommRing R]

lemma ico (r : R) : icoT r ^ 2 - icoH r ^ 3 = 1728 * icoF r ^ 5 := by
  unfold icoT icoH icoF
  ring

lemma oct (r : R) : octH r ^ 3 - octT r ^ 2 = 108 * octF r ^ 4 := by
  unfold octH octT octF
  ring

lemma leg (x : R) :
    256 * (x ^ 2 - x + 1) ^ 3 - 1728 * (x ^ 2 * (x - 1) ^ 2) =
      64 * ((x + 1) * (2 * x - 1) * (x - 2)) ^ 2 := by
  ring

end OMA.Aux_mo_150542

open OMA.Aux_mo_150542

theorem OMA.solution : type_of% @OMA.S_mo_150542.main := by
  refine ⟨fun _ _ r => ico r, ?_, ?_, fun _ _ r => oct r, ?_, fun _ _ x => leg x, ?_⟩
  · intro K _ r hf
    unfold icoJ
    field_simp
    linear_combination -ico r
  · intro K _ r hr
    constructor
    · rw [inv_neg, inv_inv]
      ring
    intro hf
    have f : icoF (-r⁻¹) = icoF r / r ^ 12 := by
      unfold icoF
      field_simp
      ring
    have h : icoH (-r⁻¹) = icoH r / r ^ 20 := by
      unfold icoH
      field_simp
      ring
    rw [f]
    refine ⟨div_ne_zero hf (pow_ne_zero _ hr), ?_⟩
    unfold icoJ
    rw [f, h]
    field_simp
  · intro K _ r hf
    constructor
    · unfold octJ
      field_simp
      linear_combination 16 * oct r
    intro hr
    have f : octF r⁻¹ = -octF r / r ^ 6 := by
      unfold octF
      field_simp
      ring
    have h : octH r⁻¹ = octH r / r ^ 8 := by
      unfold octH
      field_simp
      ring
    rw [f]
    refine ⟨div_ne_zero (neg_ne_zero.mpr hf) (pow_ne_zero _ hr), ?_⟩
    unfold octJ
    rw [f, h]
    field_simp
  · intro K _ x hx hx1
    have hd := sub_ne_zero.mpr hx1
    refine ⟨?_, ?_, ?_⟩
    · unfold lamJ
      rw [← leg]
      field_simp
    · unfold lamJ
      congr 1 <;> ring
    · unfold lamJ
      have hi : x⁻¹ - 1 = -(x - 1) / x := by
        field_simp
        ring
      rw [hi]
      field_simp
      ring
