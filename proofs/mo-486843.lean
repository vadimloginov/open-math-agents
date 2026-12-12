import OMAStatements.S_mo_486843
import Mathlib

-- Problem: mo-486843
-- Upstream: https://mathoverflow.net/questions/486843
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_486843

namespace OMA.Aux_mo_486843

variable {K : Type*} [Field K] [CharZero K]

lemma maximal : MaximalInSl (@Member K _) := by
  intro A
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    constructor
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, first]
    · rintro _ ⟨e,f,g,h,rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, first] <;> ring
  · rintro ⟨ht,h⟩
    have x := h (first 1 0 0 0) ⟨_,_,_,_,rfl⟩
    have y := h (first 0 0 0 1) ⟨_,_,_,_,rfl⟩
    have x00 := Matrix.ext_iff.mpr x 0 0
    have x01 := Matrix.ext_iff.mpr x 0 1
    have x02 := Matrix.ext_iff.mpr x 0 2
    have x03 := Matrix.ext_iff.mpr x 0 3
    have x04 := Matrix.ext_iff.mpr x 0 4
    have x10 := Matrix.ext_iff.mpr x 1 0
    have x11 := Matrix.ext_iff.mpr x 1 1
    have x12 := Matrix.ext_iff.mpr x 1 2
    have x13 := Matrix.ext_iff.mpr x 1 3
    have x14 := Matrix.ext_iff.mpr x 1 4
    have x20 := Matrix.ext_iff.mpr x 2 0
    have x21 := Matrix.ext_iff.mpr x 2 1
    have x22 := Matrix.ext_iff.mpr x 2 2
    have x23 := Matrix.ext_iff.mpr x 2 3
    have x24 := Matrix.ext_iff.mpr x 2 4
    have x41 := Matrix.ext_iff.mpr x 4 1
    have x42 := Matrix.ext_iff.mpr x 4 2
    have x43 := Matrix.ext_iff.mpr x 4 3
    have y04 := Matrix.ext_iff.mpr y 0 4
    have y03 := Matrix.ext_iff.mpr y 0 3
    simp [Matrix.mul_apply, Fin.sum_univ_succ, first, Matrix.trace, Matrix.diag] at *
    have z : A 0 0 = 0 := by
      linear_combination (ht + 3 * x01 + 2 * x12 + x23 + y04) / 5
    refine ⟨A 0 1, A 0 2, A 0 3, A 0 4, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first] <;> grind

end OMA.Aux_mo_486843

theorem OMA.solution : type_of% @OMA.S_mo_486843.main := by
  intro K _ _
  have m := OMA.Aux_mo_486843.maximal (K := K)
  refine ⟨?_, ?_, m, ?_, ?_⟩
  · exact Finite.injective_iff_bijective.mp (by decide)
  · intro a b c d
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro A
    unfold DualMember
    rw [m A.transpose, Matrix.trace_transpose]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h B hb
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (h _ hb).symm
    · intro h B hb
      have hb' : Member B.transpose.transpose := by simpa
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (h _ hb').symm
  · rintro ⟨P,Q,hq,h⟩
    obtain ⟨_,⟨a,b,c,d,rfl⟩,hx⟩ := h (first 1 0 0 0) ⟨_,_,_,_,rfl⟩
    obtain ⟨_,⟨e,f,g,k,rfl⟩,hy⟩ := h (first 0 0 0 1) ⟨_,_,_,_,rfl⟩
    have p13 := Matrix.ext_iff.mpr hx 0 3
    have p23 := Matrix.ext_iff.mpr hx 1 3
    have p33 := Matrix.ext_iff.mpr hx 2 3
    have p43 := Matrix.ext_iff.mpr hy 0 3
    have q33 := Matrix.ext_iff.mpr hq 3 3
    have q43 := Matrix.ext_iff.mpr hq 4 3
    have p14 := Matrix.ext_iff.mpr hx 0 4
    have p24 := Matrix.ext_iff.mpr hx 1 4
    have p34 := Matrix.ext_iff.mpr hx 2 4
    have p44 := Matrix.ext_iff.mpr hy 0 4
    have q34 := Matrix.ext_iff.mpr hq 3 4
    have q44 := Matrix.ext_iff.mpr hq 4 4
    simp [Matrix.mul_apply, Fin.sum_univ_succ, first] at p13 p23 p33 p43 p14 p24 p34 p44
    simp [Matrix.mul_apply, Fin.sum_univ_succ, ← p13, ← p23, ← p33, ← p43,
      ← p14, ← p24, ← p34, ← p44] at q33 q34 q43 q44
    exact (mul_ne_zero (left_ne_zero_of_mul_eq_one q33) (right_ne_zero_of_mul_eq_one q44)) (mul_eq_zero.mpr q34)
