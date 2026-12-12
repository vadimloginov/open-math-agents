import OMAStatements.S_mo_491461
import Mathlib

-- Problem: mo-491461
-- Upstream: https://mathoverflow.net/questions/491461
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_491461.main := by
  intro A _ m n h
  have splitElem (x : A) :
      x = m.gcdA n • (m • x) + m.gcdB n • (n • x) := by
    have e := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one, Nat.cast_one, mul_comm (m : ℤ), mul_comm (n : ℤ)] at e
    calc
      x = (1 : ℤ) • x := (one_smul ℤ x).symm
      _ = _ := by rw [e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
  constructor
  · apply eq_bot_iff.mpr
    intro x hx
    change m • x = 0 ∧ n • x = 0 at hx
    apply AddSubgroup.mem_bot.mpr
    simpa only [hx.1, hx.2, smul_zero, add_zero] using splitElem x
  · apply le_antisymm
    · apply sup_le
      · intro x hx
        change m • x = 0 at hx
        change (m * n) • x = 0
        rw [mul_comm, mul_smul, hx, smul_zero]
      · intro x hx
        change n • x = 0 at hx
        change (m * n) • x = 0
        rw [mul_smul, hx, smul_zero]
    · intro x hx
      change (m * n) • x = 0 at hx
      rw [splitElem x]
      apply AddSubgroup.add_mem
      · apply AddSubgroup.zsmul_mem
        apply AddSubgroup.mem_sup_right
        change n • (m • x) = 0
        rw [← mul_smul, mul_comm, hx]
      · apply AddSubgroup.zsmul_mem
        apply AddSubgroup.mem_sup_left
        change m • (n • x) = 0
        rw [← mul_smul, hx]
