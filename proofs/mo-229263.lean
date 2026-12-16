import OMAStatements.S_mo_229263
import Mathlib

-- Problem: mo-229263
-- Upstream: https://mathoverflow.net/questions/229263
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_229263.main := by
  intro H _ _ _ N hd hs hp
  obtain ⟨Q, R, S, hQ, hS, hq, hr⟩ := hp
  have inc : N.graph.topologicalClosure ≤ N.adjoint.graph :=
    N.graph.topologicalClosure_minimal
      (LinearPMap.le_graph_of_le (hs.le_adjoint hd)) (LinearPMap.adjoint_isClosed hd)
  refine le_antisymm inc ?_
  have core (y : H) :
      (Q.adjoint y, y - S.adjoint y) ∈ N.graph.topologicalClosure := by
    have hc : IsClosed {z : H | (Q.adjoint z, z - S.adjoint z) ∈ N.graph.topologicalClosure} :=
      N.graph.isClosed_topologicalClosure.preimage
        (Q.adjoint.continuous.prodMk (continuous_id.sub S.adjoint.continuous))
    apply closure_minimal _ hc (hd y)
    intro z hz
    let u : N.domain := ⟨Q.adjoint z, hq ⟨z, hz⟩⟩
    apply N.graph.le_topologicalClosure
    refine N.mem_graph_iff.mpr ⟨u, rfl, ?_⟩
    change N u = z - S.adjoint z
    apply hd.eq_of_inner_left ℂ
    intro v hv
    let w : N.domain := ⟨v, hv⟩
    change inner ℂ (N u) (w : H) = inner ℂ (z - S.adjoint z) (w : H)
    rw [hs u w, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
    rw [ContinuousLinearMap.adjoint_inner_left, hS, inner_sub_right]
  intro p hp
  obtain ⟨x, rfl⟩ := N.adjoint.mem_graph_iff'.mp hp
  have decomp : Q.adjoint (N.adjoint x) = (x : H) - R.adjoint x := by
    apply hd.eq_of_inner_left ℂ
    intro v hv
    let w : N.domain := ⟨v, hv⟩
    obtain ⟨u, hu, he⟩ := N.mem_graph_iff.mp (hQ w)
    change (u : H) = Q v at hu
    change N u = v - R v at he
    rw [ContinuousLinearMap.adjoint_inner_left, ← hu,
      LinearPMap.adjoint_isFormalAdjoint hd x u, he, inner_sub_right,
      inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  have h := core (N.adjoint x)
  rw [decomp] at h
  have d := N.adjoint.graph.sub_mem (N.adjoint.mem_graph x) (inc h)
  rw [Prod.mk_sub_mk, sub_sub_cancel, sub_sub_cancel] at d
  obtain ⟨a, ha, hb⟩ := N.adjoint.mem_graph_iff.mp d
  let b : N.domain := ⟨R.adjoint x, hr x⟩
  have e : N b = S.adjoint (N.adjoint x) := by
    exact ((hs.le_adjoint hd).2 (show (b : H) = (a : H) from ha.symm)).trans hb
  have k := N.graph.le_topologicalClosure (N.mem_graph b)
  rw [e] at k
  have t := N.graph.topologicalClosure.add_mem h k
  change ((x : H) - R.adjoint x, N.adjoint x - S.adjoint (N.adjoint x)) +
    (R.adjoint x, S.adjoint (N.adjoint x)) ∈ N.graph.topologicalClosure at t
  rwa [Prod.mk_add_mk, sub_add_cancel, sub_add_cancel] at t
