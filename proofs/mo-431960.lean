import OMAStatements.S_mo_431960
import Mathlib

-- Problem: mo-431960
-- Upstream: https://mathoverflow.net/questions/431960
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_431960

open OMA.S_mo_431960

def shifted : B →ₐ[A] A where
  toFun x := x.fst + 2 * x.snd
  map_one' := by
    change (1 : A) + 2 * 0 = 1
    simp
  map_zero' := by
    change (0 : A) + 2 * 0 = 0
    simp
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
    ring
  map_mul' x y := by
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, smul_eq_mul]
    have h : (2 : A) * 2 = 0 := by decide
    change x.fst * y.fst + 2 * (x.fst * y.snd + y.fst * x.snd) =
      (x.fst + 2 * x.snd) * (y.fst + 2 * y.snd)
    calc
      _ = (x.fst + 2 * x.snd) * (y.fst + 2 * y.snd) -
          (2 * 2) * (x.snd * y.snd) := by ring
      _ = _ := by rw [h]; simp
  commutes' r := by
    change r + 2 * 0 = r
    simp

end OMA.Aux_mo_431960

theorem OMA.solution : type_of% @OMA.S_mo_431960.main := by
  open OMA.S_mo_431960 OMA.Aux_mo_431960 in
  refine ⟨shifted, TrivSqZeroExt.fstHom A A A, ?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨TrivSqZeroExt.inl r, ?_⟩
    change r + 2 * 0 = r
    simp
  · exact TrivSqZeroExt.fst_surjective
  · intro p hp
    have h2 : (2 : A) ∈ p := by
      exact (hp.mem_or_mem_of_mul_eq_zero (by decide : (2 : A) * 2 = 0)).elim id id
    apply RingHom.ext
    intro x
    change Ideal.Quotient.mk p (x.fst + 2 * x.snd) = Ideal.Quotient.mk p x.fst
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr h2, zero_mul, add_zero]
  · rintro ⟨h, hh⟩
    have he := AlgHom.congr_fun hh (TrivSqZeroExt.inr (1 : A))
    change h 0 = (0 : A) + 2 * 1 at he
    rw [map_zero, mul_one, zero_add] at he
    exact (by decide : (0 : A) ≠ 2) he
