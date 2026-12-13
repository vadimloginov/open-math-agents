import OMAStatements.S_mo_240336
import Mathlib

-- Problem: mo-240336
-- Upstream: https://mathoverflow.net/questions/240336
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix
namespace OMA.Aux_mo_240336

abbrev G := GL (Fin 2) ℂ

lemma rigid (A B : G) (h : B * A * B⁻¹ = A ^ 2) (hf : A ^ 5 = 1) : A = 1 := by
  let M := A.val
  have hd : M.det = 1 := by
    have d := congrArg GeneralLinearGroup.det h
    rw [map_mul, map_mul, map_inv, map_pow, mul_comm _ (GeneralLinearGroup.det A),
      mul_assoc, mul_inv_cancel, mul_one, sq] at d
    exact congrArg Units.val (mul_left_cancel (show GeneralLinearGroup.det A * GeneralLinearGroup.det A =
      GeneralLinearGroup.det A * 1 by rw [← d, mul_one]))
  have ht : M.trace = (M ^ 2).trace := by
    have e := congrArg (fun x : G => x.val.trace) h
    change (B.val * M * (B⁻¹).val).trace = (M ^ 2).trace at e
    rwa [trace_mul_cycle, (show (B⁻¹).val * B.val = 1 from B.inv_val), one_mul] at e
  have f : M ^ 5 = 1 := congrArg Units.val hf
  have t : M.trace = 2 ∨ M.trace = -1 := by
    rw [← sub_eq_zero, ← add_eq_zero_iff_eq_neg, ← mul_eq_zero]
    rw [det_fin_two] at hd
    simp only [trace_fin_two, sq, Matrix.mul_apply, Fin.sum_univ_two] at ht ⊢
    linear_combination -ht + 2 * hd
  have ch : M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trace_fin_two, det_fin_two, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hd, one_smul] at ch
  apply Units.ext
  change M = 1
  rcases t with t | t
  · rw [t, two_smul] at ch
    have e : M ^ 5 = M + M + M + M + M - 1 - 1 - 1 - 1 := by
      rw [show 5 = 2 + 2 + 1 from rfl, pow_succ, pow_add, ch]
      simp only [sub_mul, add_mul, one_mul, mul_sub, mul_add, mul_one, ← sq M, ch]
      abel
    rw [f] at e
    ext i j
    have g := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X i j) e
    simp only [Matrix.add_apply, Matrix.sub_apply] at g
    linear_combination -g / 5
  · rw [t, neg_smul, one_smul] at ch
    have e : M ^ 3 = 1 := by
      rw [pow_succ, ch, sub_mul, neg_mul, ← sq, ch, one_mul]
      abel
    calc
      M = M ^ 3 * M ^ 3 := by rw [← pow_add, show 3 + 3 = 5 + 1 from rfl, pow_succ, f, one_mul]
      _ = 1 := by rw [e, one_mul]

end OMA.Aux_mo_240336

open OMA.Aux_mo_240336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240336.main) := by
  rintro ⟨φ, hi⟩
  let a := finRotate 5
  let b : Equiv.Perm (Fin 5) :=
    ⟨![0,2,4,1,3], ![0,3,1,4,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
  have ha : a ^ 5 = 1 := by decide
  have hb : b * a * b⁻¹ = a ^ 2 := by decide
  have hn : a ≠ 1 := by decide
  let Z := Subgroup.center G
  let q := QuotientGroup.mk' Z
  obtain ⟨A, hA⟩ := QuotientGroup.mk'_surjective Z (φ a)
  obtain ⟨B, hB⟩ := QuotientGroup.mk'_surjective Z (φ b)
  change q A = φ a at hA
  change q B = φ b at hB
  let C := B * A * B⁻¹ * (A ^ 2)⁻¹
  have hc : q C = 1 := by
    simp only [C, map_mul, map_inv, map_pow, hA, hB]
    rw [← map_inv, ← map_mul, ← map_mul, hb, map_pow, mul_inv_cancel]
  have comm := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff C).mp hc)
  let X := C * A
  have hx : B * X * B⁻¹ = X ^ 2 := by
    unfold X
    rw [← mul_assoc, comm B, mul_assoc C, mul_assoc C, (show Commute C A from (comm A).symm).mul_pow,
      sq C, mul_assoc C]
    congr 1
    unfold C
    group
  have hq : q X = φ a := by rw [show X = C * A from rfl, map_mul, hc, one_mul, hA]
  have h5 : q (X ^ 5) = 1 := by rw [map_pow, hq, ← map_pow, ha, map_one]
  have k := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff (X ^ 5)).mp h5) B
  have e : X ^ 5 = 1 := by
    have d : X ^ 5 = X ^ 5 * X ^ 5 := by
      calc
        X ^ 5 = B * X ^ 5 * B⁻¹ := by rw [k, mul_assoc, mul_inv_cancel, mul_one]
        _ = (B * X * B⁻¹) ^ 5 := by simp only [pow_succ, pow_zero]; group
        _ = X ^ 5 * X ^ 5 := by rw [hx]; group
    exact mul_left_cancel (show X ^ 5 * X ^ 5 = X ^ 5 * 1 by rw [← d, mul_one])
  exact hn (hi (by rw [← hq, rigid X B hx e, map_one, map_one]))
