import OMAStatements.S_mo_423858
import Mathlib

-- Problem: mo-423858
-- Upstream: https://mathoverflow.net/questions/423858
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_423858.main := by
  constructor
  · intro X _ _ _ _ _ E hc hp hu hb
    obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hc hu
    apply hp i
    rw [(E i).eq_top_of_nonempty_interior' hi]
    rfl
  · intro n
    let a : ℝ := 1 / ((n : ℝ) + 1)
    let b : ℝ := 1 / ((n : ℝ) + 2)
    have h : b < a := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    constructor
    · intro c hc
      change Summable (fun k : ℕ => |c k| * Real.exp (a * k)) at hc
      change Summable (fun k : ℕ => |c k| * Real.exp (b * k))
      refine hc.of_nonneg_of_le (fun k => by positivity) fun k => ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg k))) (abs_nonneg _)
    · let c : ℕ → ℝ := fun k => Real.exp (-a * k)
      have mem (r : ℝ) : c ∈ OMA.S_mo_423858.analyticBand r ↔ r < a := by
        change Summable (fun k : ℕ => |Real.exp (-a * k)| * Real.exp (r * k)) ↔ _
        have e (k : ℕ) : -a * k + r * k = (k : ℝ) * (r - a) := by ring
        simp only [abs_of_pos (Real.exp_pos _), ← Real.exp_add, e,
          Real.summable_exp_nat_mul_iff, sub_neg]
      exact ⟨c, (mem b).mpr h, fun ha => (lt_irrefl a) ((mem a).mp ha)⟩
