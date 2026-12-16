import OMAStatements.S_mo_167918
import Mathlib

-- Problem: mo-167918
-- Upstream: https://mathoverflow.net/questions/167918
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_167918

open PadicInt

def asIdeal (H : AddSubgroup ℤ_[2]) (hc : IsClosed (H : Set ℤ_[2])) : Ideal ℤ_[2] where
  __ := H.toAddSubmonoid
  smul_mem' a x hx := by
    change a * x ∈ H
    exact denseRange_natCast.induction_on (p := fun b : ℤ_[2] => b * x ∈ H) a
      (hc.preimage (continuous_id.mul continuous_const)) fun n => by
        simpa using H.nsmul_mem hx n

lemma form (H : AddSubgroup ℤ_[2]) (hc : IsClosed (H : Set ℤ_[2])) (hn : H ≠ ⊥) :
    ∃ n : ℕ, asIdeal H hc = Ideal.span {(↑(2 : ℕ) : ℤ_[2]) ^ n} := by
  apply ideal_eq_span_pow_p
  intro h
  exact hn (congrArg Submodule.toAddSubgroup h)

lemma rankOne (H : AddSubgroup ℤ_[2]) (ho : IsOpen (H : Set ℤ_[2])) :
    OMA.S_mo_167918.HasRank H 1 := by
  have hn : H ≠ ⊥ := by
    rintro rfl
    have : DiscreteTopology ℤ_[2] := discreteTopology_iff_isOpen_singleton_zero.mpr ho
    have : Finite ℤ_[2] := finite_of_compact_of_discrete
    exact not_finite ℤ_[2]
  have hc := H.isClosed_of_isOpen ho
  obtain ⟨n, he⟩ := form H hc hn
  let x : ℤ_[2] := (↑(2 : ℕ) : ℤ_[2]) ^ n
  have hx : x ∈ H := by
    change x ∈ asIdeal H hc
    rw [he]
    exact Ideal.subset_span (Set.mem_singleton x)
  constructor
  · refine ⟨{x}, Finset.card_singleton _, ?_⟩
    rw [Finset.coe_singleton]
    let K := (AddSubgroup.closure ({x} : Set ℤ_[2])).topologicalClosure
    refine le_antisymm (AddSubgroup.topologicalClosure_minimal _
      ((AddSubgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hx)) hc) ?_
    change asIdeal H hc ≤ asIdeal K (AddSubgroup.isClosed_topologicalClosure _)
    rw [he]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure (Set.mem_singleton x))))
  · intro S h
    by_contra! hsmall
    have hs : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    apply hn
    rw [← h]
    exact le_bot_iff.mp (AddSubgroup.topologicalClosure_minimal _
      ((AddSubgroup.closure_le _).mpr (by simp)) (by simp))

end OMA.Aux_mo_167918

open OMA.Aux_mo_167918 in
theorem OMA.solution : type_of% @OMA.S_mo_167918.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ?_, 1, rankOne _ (by simp), ?_⟩
  · intro H hm hc
    let f : ℕ →o Ideal ℤ_[2] := ⟨fun i => asIdeal (H i) (hc i), fun _ _ h => hm h⟩
    obtain ⟨i, hi⟩ := WellFoundedGT.monotone_chain_condition f
    exact ⟨i, fun j hj => congrArg Submodule.toAddSubgroup (hi j hj)⟩
  · intro H _ hc hn
    obtain ⟨n, he⟩ := form H hc hn
    apply H.isOpen_of_mem_nhds (g := 0)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℤ_[2])
      (show 0 < (↑(2 : ℕ) : ℝ) ^ (-(n : ℤ)) by positivity)) ?_
    intro x hx
    change x ∈ asIdeal H hc
    rw [he, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le
  · intro H ho
    exact ⟨1, rankOne H ho, by simp⟩
