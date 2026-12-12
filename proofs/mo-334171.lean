import OMAStatements.S_mo_334171
import Mathlib

-- Problem: mo-334171
-- Upstream: https://mathoverflow.net/questions/334171
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_334171

theorem OMA.solution : type_of% @OMA.S_mo_334171.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ z w s hz
    refine ⟨by simp [matDet, bundleTrans], ?_, ?_, ?_⟩ <;>
      funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, bundleTrans, bundleTransInv, matOne, matDiag] <;> grind
  · intro R _ k z w t u hz ht
    have hs : t ^ k * u ^ k = 1 := by rw [← mul_pow, ht, one_pow]
    refine ⟨by simp [matDet, gaugeInf], ?_, by simp [matDet, gaugeZero], ?_, ?_⟩ <;>
      funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, gaugeInf, gaugeInfInv, gaugeZero, gaugeZeroInv, bundleTrans,
        matOne, matDiag] <;> grind
  · intro R _ h
    rintro ⟨a, b, c, d, e, f, g, l, p, q, r, s, _, hb, _, hd, hm⟩
    have hf : f 0 = 0 := (congrFun hb 1).symm
    have hl : l 0 = 0 := (congrFun hd 1).symm
    have entries (i j : Fin 2) := congrFun (congrFun hm i) j
    have h00 := entries 0 0
    have h01 := entries 0 1
    have h10 := entries 1 0
    have h11 := entries 1 1
    simp [matMul, matOne, hf, hl] at h00 h01 h10 h11
    apply h
    calc
      0 = (e 0 * q 0) * (g 0 * p 0) := by rw [h01, zero_mul]
      _ = (e 0 * p 0) * (g 0 * q 0) := by ring
      _ = 1 := by rw [h00, h11, one_mul]
