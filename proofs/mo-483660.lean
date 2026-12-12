import OMAStatements.S_mo_483660
import Mathlib

-- Problem: mo-483660
-- Upstream: https://mathoverflow.net/questions/483660
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_483660.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q v hq hv
    constructor
    · apply Quaternion.star_eq_neg.mp
      rw [star_mul, star_mul, star_star, Quaternion.star_eq_neg.mpr hv,
        neg_mul, mul_neg, mul_assoc]
    · simp only [map_mul, Quaternion.normSq_star, hq, one_mul, mul_one]
  · intro a b v
    simp only [star_mul, mul_assoc]
  · intro q v w c
    constructor
    · rw [mul_add, add_mul]
    · rw [mul_smul_comm, smul_mul_assoc]
  · intro q hq
    constructor
    · intro h
      have comm (v : Quaternion ℝ) (hv : v.re = 0) : q * v = v * q := by
        have e := congrArg (fun x => x * q) (h v hv)
        change q * v * star q * q = v * q at e
        rwa [mul_assoc (q * v), Quaternion.star_mul_self, hq, Quaternion.coe_one, mul_one] at e
      have hi := comm ⟨0, 1, 0, 0⟩ rfl
      have hj := comm ⟨0, 0, 1, 0⟩ rfl
      have k (v : Quaternion ℝ) (e : q * v = v * q) :=
        (Quaternion.imK_mul q v).symm.trans ((congrArg (fun t : Quaternion ℝ => t.imK) e).trans (Quaternion.imK_mul v q))
      have j (v : Quaternion ℝ) (e : q * v = v * q) :=
        (Quaternion.imJ_mul q v).symm.trans ((congrArg (fun t : Quaternion ℝ => t.imJ) e).trans (Quaternion.imJ_mul v q))
      have a := k _ hj
      have b := k _ hi
      have c := j _ hi
      simp at a b c
      have x : q.imI = 0 := by linarith
      have y : q.imJ = 0 := by linarith
      have z : q.imK = 0 := by linarith
      simp [Quaternion.normSq_def', x, y, z] at hq
      rcases hq with r | r
      · left
        exact QuaternionAlgebra.ext r x y z
      · right
        apply QuaternionAlgebra.ext
        · exact r
        · change q.imI = -(0 : ℝ)
          simp [x]
        · change q.imJ = -(0 : ℝ)
          simp [y]
        · change q.imK = -(0 : ℝ)
          simp [z]
    · rintro (rfl | rfl) v _ <;> simp
