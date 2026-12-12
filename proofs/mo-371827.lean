import OMAStatements.S_mo_371827
import Mathlib

-- Problem: mo-371827
-- Upstream: https://mathoverflow.net/questions/371827
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_371827.main := by
  intro X A h r s hrs f hf
  obtain ⟨φ, g, hφ, hg⟩ := h f hf
  refine ⟨Set.range (fun n : ℕ => φ (2 * n)), ?_⟩
  rintro ⟨x, hlo, hhi⟩
  by_cases hx : r < g x
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ((hg x).eventually (lt_mem_nhds hx))
    exact (hN (2 * N) (by omega)).not_ge (hlo _ ⟨N, rfl⟩)
  · have hs : g x < s := lt_of_le_of_lt (le_of_not_gt hx) hrs
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hg x).eventually (gt_mem_nhds hs))
    apply (hN (2 * N + 1) (by omega)).not_ge
    apply hhi
    rintro ⟨k, hk⟩
    have he : 2 * k = 2 * N + 1 := hφ.injective hk
    omega
