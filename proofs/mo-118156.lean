import OMAStatements.S_mo_118156
import Mathlib

-- Problem: mo-118156
-- Upstream: https://mathoverflow.net/questions/118156
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_118156

lemma halves (a b k : ℤ) (h : a ^ 2 - a * b + b ^ 2 = 2 * k) :
    ∃ x y : ℤ, a = 2 * x ∧ b = 2 * y := by
  rcases Int.even_or_odd a with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
    rcases Int.even_or_odd b with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨x, y, by omega, by omega⟩
  all_goals
    rw [hx, hy] at h
    ring_nf at h
    omega

lemma descent (a b c d : ℤ)
    (h : a ^ 2 - a * b + b ^ 2 = 2 * (c ^ 2 - c * d + d ^ 2)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases hz : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  · exact hz
  obtain ⟨x, y, rfl, rfl⟩ := halves a b _ h
  have hc : c ^ 2 - c * d + d ^ 2 = 2 * (x ^ 2 - x * y + y ^ 2) := by
    linarith
  obtain ⟨u, v, rfl, rfl⟩ := halves c d _ hc
  have small := descent x y u v (by linarith)
  omega
termination_by a.natAbs + b.natAbs + c.natAbs + d.natAbs
decreasing_by omega

end OMA.Aux_mo_118156

theorem OMA.solution : type_of% @OMA.S_mo_118156.main := by
  exact OMA.Aux_mo_118156.descent
