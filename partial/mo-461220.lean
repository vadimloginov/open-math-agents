import OMAStatements.S_mo_461220
import Mathlib
-- ID: mo-461220
-- UTC: 2026-12-22T11:31:51Z
-- SHA: 1af2b28af7cfddd0ef91cae7834f4e7cf0247cee
-- Model: GPT-6
-- It remains to show that π₁(SO(3)/H) is finite and surjects onto the
-- component group Q of H. The reduction below works for any such group P.
open OMA.S_mo_461220

theorem OMA.partial_1 (H : Subgroup SO3) (P Q : Type) [Group P] [Group Q]
    [Finite P] (q : H →* Q) (hq : Function.Surjective q)
    (hc : ∀ h, q h = 1 ↔ h ∈ identityComponent H)
    (p : P →* Q) (hp : Function.Surjective p)
    (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [T2Space V]
    (Γ : Representation ℂ H V) (hi : IsIrrep Γ) (ht : IsContinuousRep Γ) :
    (∀ h : H, h ∈ identityComponent H → Γ h = 1) ↔
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (ρ : Representation ℂ P W), IsIrrep ρ ∧
        Nonempty ((H ⧸ Γ.ker) ≃* (P ⧸ ρ.ker)) := by
  constructor
  · intro h
    let e := QuotientGroup.quotientKerEquivOfSurjective q hq
    let f := QuotientGroup.lift q.ker (QuotientGroup.mk' Γ.ker)
      (fun x hx => (QuotientGroup.eq_one_iff x).mpr (h x ((hc x).mp hx)))
    let g := f.comp (e.symm.toMonoidHom.comp p)
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨z, hz⟩ := hp (e (QuotientGroup.mk x))
      refine ⟨z, ?_⟩
      change f (e.symm (p z)) = _
      rw [hz, e.symm_apply_apply]
      rfl
    let L := QuotientGroup.lift Γ.ker Γ le_rfl
    let ρ : Representation ℂ P V := L.comp g
    refine ⟨V, inferInstance, inferInstance, ρ, ⟨hi.1, hi.2.1, ?_⟩, ?_⟩
    · intro U hU
      apply hi.2.2 U
      intro x v hv
      obtain ⟨y, hy⟩ := hg (QuotientGroup.mk x)
      have hh := hU y v hv
      change L (g y) v ∈ U at hh
      rw [hy] at hh
      exact hh
    · have hk : g.ker = ρ.ker := by
        ext y
        change g y = 1 ↔ L (g y) = 1
        obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (g y)
        rw [← hx]
        exact QuotientGroup.eq_one_iff x
      exact ⟨(QuotientGroup.quotientKerEquivOfSurjective g hg).symm.trans
        (QuotientGroup.quotientMulEquivOfEq hk)⟩
  · rintro ⟨W, _, _, ρ, _, ⟨e⟩⟩ x hx
    have : Finite (H ⧸ Γ.ker) := e.toEquiv.finite_iff.mpr inferInstance
    apply LinearMap.ext
    intro v
    let a : H → V := fun y => Γ y v
    have ha : Continuous a := ht.comp (continuous_id.prodMk continuous_const)
    have hf : (a '' connectedComponent (1 : H)).Finite := by
      let L := QuotientGroup.lift Γ.ker Γ le_rfl
      apply (Set.finite_range (fun y => L y v)).subset
      rintro _ ⟨y, _, rfl⟩
      exact ⟨QuotientGroup.mk y, rfl⟩
    have he : a x = a 1 := by
      by_contra hn
      exact (isPreconnected_connectedComponent.image a ha.continuousOn).infinite_of_nontrivial
        ⟨_, ⟨x, hx, rfl⟩, _, ⟨1, mem_connectedComponent, rfl⟩, hn⟩ hf
    simpa [a] using he
