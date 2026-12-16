import OMAStatements.S_mo_33741
import Mathlib

-- Problem: mo-33741
-- Upstream: https://mathoverflow.net/questions/33741
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_33741 in
theorem OMA.solution : type_of% @OMA.S_mo_33741.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel⟩
  · intro A Q
    simp [gysinPush, ptMul, ptLift, htMul, htAdd, htSub, htNeg, htZero, cp2Mul, cp2Add, cp2Neg, cp2Zero, c1TCP2, htFromCP2]
  · intro d
    simp [integrateHT, thomA1, classU, critClass, c1TCP2, c2TCP2, chernTCP2, cp2One, cp2H, cp2Scale, htT, htMul, htAdd, htSub, htNeg, cp2Mul, cp2Add, cp2Neg, cp2Zero, htFromCP2]
    grind
  · intro d
    simp [integrateHT, thomA2, gysinPush, ptMul, ptLift, ptAdd, ptScale, ptX, htOne, htZero, htScale, classU, critClass, c1TCP2, c2TCP2, chernTCP2, cp2One, cp2H, cp2Scale, htT, htMul, htAdd, htSub, htNeg, cp2Mul, cp2Add, cp2Neg, cp2Zero, htFromCP2]
    grind
  · intro d
    simp [integrateHT, thomA3, gysinPush, ptMul, ptLift, ptAdd, ptScale, ptX, htOne, htZero, htScale, classU, critClass, c1TCP2, c2TCP2, chernTCP2, cp2One, cp2H, cp2Scale, htT, htMul, htAdd, htSub, htNeg, cp2Mul, cp2Add, cp2Neg, cp2Zero, htFromCP2]
    grind
