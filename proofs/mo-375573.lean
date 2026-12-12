import OMAStatements.S_mo_375573
import Mathlib

-- Problem: mo-375573
-- Upstream: https://mathoverflow.net/questions/375573
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_375573.main := by
  intro N hN
  let : NeZero N := ⟨by omega⟩
  let S : Submonoid (Matrix.SpecialLinearGroup (Fin 3) (ZMod N)) :=
    { carrier := {A | A.1 2 0 = 0 ∧ A.1 2 1 = 0}
      one_mem' := by
        change (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) 2 0 = 0 ∧
          (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) 2 1 = 0
        simp
      mul_mem' := by
        intro A B hA hB
        obtain ⟨a, b⟩ := hA
        obtain ⟨c, d⟩ := hB
        change (A.1 * B.1) 2 0 = 0 ∧ (A.1 * B.1) 2 1 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_succ, a, b, c, d] }
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod N)) :=
    { S with
      inv_mem' := by
        intro A hA
        have e : A ^ (orderOf A - 1) = A⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos A), pow_orderOf_eq_one]
        rw [← e]
        exact S.pow_mem hA _ }
  let f : Matrix.SpecialLinearGroup (Fin 3) ℤ →*
      Matrix.SpecialLinearGroup (Fin 3) (ZMod N) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  refine ⟨H.comap f, ?_, ⟨?_⟩⟩
  · intro M
    change ((M.1 2 0 : ZMod N) = 0 ∧ (M.1 2 1 : ZMod N) = 0) ↔ _
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  · rw [Subgroup.index_comap, Subgroup.relIndex]
    exact Subgroup.index_ne_zero_of_finite
