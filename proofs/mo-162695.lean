import OMAStatements.S_mo_162695
import Mathlib

-- Problem: mo-162695
-- Upstream: https://mathoverflow.net/questions/162695
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux162695

theorem deg_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = ∑ u : V, if G.Adj v u then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]

theorem deg_part {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : V → Fin k) (hpart : ∀ u v : V, G.Adj u v → c u ≠ c v) (p : Fin k) (v : V)
    (hv : c v = p) :
    G.degree v = ∑ u ∈ Finset.univ.filter (fun u => c u ≠ p), if G.Adj v u then 1 else 0 := by
  rw [deg_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj v u
  · have := hpart v u h
    rw [if_pos h, if_pos (by rw [← hv]; exact this.symm)]
  · simp [h]

theorem cross {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : V → Fin k) (hpart : ∀ u v : V, G.Adj u v → c u ≠ c v) (p : Fin k) :
    ∑ v ∈ Finset.univ.filter (fun u => c u = p), G.degree v =
      ∑ u ∈ Finset.univ.filter (fun u => c u ≠ p),
        ∑ v ∈ Finset.univ.filter (fun u => c u = p), if G.Adj u v then 1 else 0 := by
  rw [Finset.sum_congr rfl (fun v hv => deg_part G c hpart p v (Finset.mem_filter.1 hv).2),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm]

end OMA.Aux162695

open OMA.Aux162695 in
theorem OMA.solution : type_of% @OMA.S_mo_162695.main := by
  intro V _ _ G _ k c hpart
  refine ⟨fun v => ?_, fun p => ?_, fun c2 hc2 => ?_⟩
  · rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.filter (fun u => c u ≠ c v) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      simpa using (hpart v u hu).symm
    have hcard : (Finset.univ.filter (fun u => c u = c v)).card +
        (Finset.univ.filter (fun u => c u ≠ c v)).card = Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_filter_add_card_filter_not _
    have := Finset.card_le_card hsub
    omega
  · rw [cross G c hpart p]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [deg_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  · have h0 := cross G c2 hc2 0
    have h1 := cross G c2 hc2 1
    have f0 : Finset.univ.filter (fun u => c2 u ≠ 0) = Finset.univ.filter (fun u => c2 u = 1) := by
      ext u; simp; omega
    have f1 : Finset.univ.filter (fun u => c2 u ≠ 1) = Finset.univ.filter (fun u => c2 u = 0) := by
      ext u; simp; omega
    rw [f0] at h0
    rw [f1] at h1
    rw [h0, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [G.adj_comm]
