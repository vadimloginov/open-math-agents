import OMAStatements.S_mo_248964
import Mathlib

-- Problem: mo-248964
-- Upstream: https://mathoverflow.net/questions/248964
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_248964

open OMA.S_mo_248964

variable {G H : Type} [Group G] [Group H]

lemma finiteKer [Finite H] (f : G →* H) : Finite (G ⧸ f.ker) :=
  Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective

lemma invariant (φ : MulAut G) {g : G} (hg : g ∈ finiteResidual G) :
    φ g ∈ finiteResidual G := by
  simp only [finiteResidual, Subgroup.mem_iInf] at hg ⊢
  intro N hN hF
  let f := (QuotientGroup.mk' N).comp φ.toMonoidHom
  exact (QuotientGroup.eq_one_iff (N := N) (φ g)).mp
    (hg f.ker (by infer_instance) (finiteKer f))

end OMA.Aux_mo_248964

open OMA.S_mo_248964 OMA.Aux_mo_248964

theorem OMA.solution : type_of% @OMA.S_mo_248964.main := by
  intro G inst
  constructor
  · intro φ
    ext g
    change φ g ∈ finiteResidual G ↔ g ∈ finiteResidual G
    exact ⟨fun h => by simpa using invariant φ.symm h, invariant φ⟩
  have hn : (finiteResidual G).Normal := by
    unfold finiteResidual
    exact Subgroup.normal_iInf_normal fun N =>
      Subgroup.normal_iInf_normal fun hN =>
        Subgroup.normal_iInf_normal fun _ => hN
  refine ⟨hn, ?_⟩
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  by_contra h
  apply hx
  apply (QuotientGroup.eq_one_iff g).mpr
  simp only [finiteResidual, Subgroup.mem_iInf]
  intro N hN hF
  have le : finiteResidual G ≤ (QuotientGroup.mk' N).ker := by
    rw [QuotientGroup.ker_mk']
    intro y hy
    simp only [finiteResidual, Subgroup.mem_iInf] at hy
    exact hy N hN hF
  let f := QuotientGroup.lift (finiteResidual G) (QuotientGroup.mk' N) le
  have hm : (g : G ⧸ finiteResidual G) ∈ f.ker := by
    by_contra hm
    exact h ⟨f.ker, by infer_instance, finiteKer f, hm⟩
  exact (QuotientGroup.eq_one_iff g).mp hm
