import OMAStatements.S_mo_446855
import Mathlib

-- Problem: mo-446855
-- Upstream: https://mathoverflow.net/questions/446855
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_446855

open Matrix

lemma lower {k N : ℕ} (A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod N))
    (h : A * B = 1) (ha : A.toBlocks₂₁ = 0) : B.toBlocks₂₁ = 0 := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj, ha, zero_mul, zero_mul, zero_add, zero_add] at h
  have hd := mul_eq_one_comm.mp h.2.2.2
  rw [← one_mul B.toBlocks₂₁, ← hd, Matrix.mul_assoc, h.2.2.1, mul_zero]

end OMA.Aux_mo_446855

theorem OMA.solution : type_of% @OMA.S_mo_446855.main := by
  intro k N
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp
  · intro A B ha hb i j
    rw [Units.val_mul, Matrix.mul_apply]
    apply Finset.dvd_sum
    intro x _
    cases x with
    | inl t => exact dvd_mul_of_dvd_left (ha i t) _
    | inr t => exact dvd_mul_of_dvd_right (hb t j) _
  · intro A ha i j
    let f : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ →+*
        Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod N) :=
      (Int.castRingHom (ZMod N)).mapMatrix
    have h : f A.val * f (A⁻¹).val = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hz : (f A.val).toBlocks₂₁ = 0 := by
      ext a b
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (ha a b)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    exact Matrix.ext_iff.mpr (OMA.Aux_mo_446855.lower _ _ h hz) i j
