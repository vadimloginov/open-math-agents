import OMAStatements.S_mo_419050
import Mathlib

-- Problem: mo-419050
-- Upstream: https://mathoverflow.net/questions/419050
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_419050.main := by
  intro R D E I J _ _ _ _ _ _ _ a b d S _ _
  have expand : ∀ (T : Type) [CommRing T] [Algebra R T] (g : E →ₗ[R] T) (k : J),
      g (d (a k)) = ∑ i, algebraMap R T (b.equivFun (d (a k)) i) * g (b i) := by
    intro T _ _ g k
    conv_lhs => rw [← b.sum_repr (d (a k))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.smul_def, Module.Basis.equivFun_apply]
  have cutsL : ∀ (T : Type) [CommRing T] [Algebra R T] (q : (E ⧸ LinearMap.range d) →ₗ[R] T),
      OMA.S_mo_419050.cuts a b d (OMA.S_mo_419050.coords b (LinearMap.range d) q) := by
    intro T _ _ q k
    have h := expand T (q.comp (LinearMap.range d).mkQ) k
    have h0 : (q.comp (LinearMap.range d).mkQ) (d (a k)) = 0 := by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self d (a k)), map_zero]
    rw [h0] at h
    exact h.symm
  refine ⟨?_, ?_, ?_⟩
  · intro j u hj
    constructor
    · intro hc
      let g : E →ₗ[R] S := b.constr ℕ u
      have hle : LinearMap.range d ≤ LinearMap.ker g := by
        have hz : g.comp d = 0 := by
          refine a.ext fun k => ?_
          rw [LinearMap.comp_apply, expand S g k, LinearMap.zero_apply]
          simp only [g, Module.Basis.constr_basis]
          exact hc k
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hz, LinearMap.zero_apply]
      refine ⟨(LinearMap.range d).liftQ g hle, ⟨?_, ?_⟩, ?_⟩
      · simp only [OMA.S_mo_419050.coords, Submodule.mkQ_apply, Submodule.liftQ_apply, g,
          Module.Basis.constr_basis]; exact hj
      · funext i; simp only [OMA.S_mo_419050.coords, Submodule.mkQ_apply, Submodule.liftQ_apply,
          g, Module.Basis.constr_basis]
      · rintro q ⟨_, hq⟩
        refine Submodule.linearMap_qext _ (b.ext fun i => ?_)
        have := congrFun hq i
        simp only [OMA.S_mo_419050.coords, Submodule.mkQ_apply] at this
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, g,
          Module.Basis.constr_basis, this]
    · rintro ⟨q, ⟨_, hq⟩, _⟩
      rw [← hq]
      exact cutsL S q
  · intro T _ _ f q
    refine ⟨rfl, ?_⟩
    exact cutsL T (f.toLinearMap.comp q)
  · intro q k v hv
    have hc : OMA.S_mo_419050.coords b (LinearMap.range d) (v • q) =
        (fun i => v * OMA.S_mo_419050.coords b (LinearMap.range d) q i) := rfl
    refine ⟨?_, hc, ?_⟩
    · rw [hc]; exact hv
    · rw [← hc]; exact cutsL S (v • q)
