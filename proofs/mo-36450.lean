import OMAStatements.S_mo_36450
import Mathlib

-- Problem: mo-36450
-- Upstream: https://mathoverflow.net/questions/36450
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.MonoidalCategory


namespace OMA.Aux_mo_36450
open Representation TensorProduct
variable {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
  (U : Rep k H) (W : Rep k G)

noncomputable def F : IndV φ W.ρ →ₗ[k] U →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ :=
  Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.lift _ _ _ fun h : H =>
      ((TensorProduct.mk k U W).flip.compl₂ (U.ρ h)).compr₂
        (IndV.mk φ (Rep.res φ U ⊗ W).ρ h)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g => by
      ext h w u
      simpa using Coinvariants.mk_self_apply
        (Representation.tprod ((leftRegular k H).comp φ) (Rep.res φ U ⊗ W).ρ) g
        (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] (U.ρ h u ⊗ₜ[k] w))

noncomputable def forward : U ⊗ Rep.ind φ W ⟶ Rep.ind φ (Rep.res φ U ⊗ W) :=
  Rep.ofHom ⟨TensorProduct.lift (F φ U W).flip, fun g => by
    ext u h w
    simp [F]⟩

noncomputable def back : Rep.ind φ (Rep.res φ U ⊗ W) ⟶ U ⊗ Rep.ind φ W :=
  (Rep.indResHomEquiv φ _ _).symm
    (Rep.ofHom ⟨(IndV.mk φ W.ρ 1).lTensor U, fun g => by
      ext u w
      simp [← Coinvariants.mk_inv_tmul]⟩)

noncomputable def iso : U ⊗ Rep.ind φ W ≅ Rep.ind φ (Rep.res φ U ⊗ W) where
  hom := forward φ U W
  inv := back φ U W
  hom_inv_id := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply TensorProduct.ext
    ext u h w
    simp [forward, F, back, Rep.indResHomEquiv]
  inv_hom_id := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply IndV.hom_ext
    intro h
    apply TensorProduct.ext
    ext u w
    simp [forward, F, back, Rep.indResHomEquiv]

lemma counit (h : H) (u : U) :
    ((Rep.indResAdjunction k φ).counit.app U).hom
      (IndV.mk φ (Rep.res φ U).ρ h u) = U.ρ h⁻¹ u := by
  simp [Rep.indResAdjunction, Rep.indResHomEquiv]

end OMA.Aux_mo_36450

open OMA.Aux_mo_36450

theorem OMA.solution : type_of% @OMA.S_mo_36450.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k G H _ _ _ φ U W
    exact ⟨iso φ U W, fun u h w => by simp [iso, forward, F]⟩
  · intro k H _ _ S _ _ U W tr
    refine ⟨iso S.subtype U (Rep.res S.subtype W), ?_⟩
    suffices he : U ◁ tr W = (iso S.subtype U (Rep.res S.subtype W)).hom ≫ tr (U ⊗ W) from
      ⟨he, fun n => by rw [he]; exact (groupCohomology.functor k H n).map_comp _ (tr (U ⊗ W))⟩
    simp only [tr, Rep.coindResAdjunction_counit_app, Iso.hom_inv_id_assoc]
    apply Rep.hom_ext
    erw [Rep.hom_comp]
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext
    ext u h w
    simp [iso, forward, F, Rep.indResAdjunction, Rep.indResHomEquiv]
    exact (counit S.subtype (U ⊗ W) h (TensorProduct.tmul k (U.ρ h u) w)).trans
      (by simp) |>.symm
  · intro k H _ _ S _ s hs U W u hu v hv
    have eq : TensorProduct.tmul k (∑ q : H ⧸ S, W.ρ (s q) u) v =
        ∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v) := by
      simp [TensorProduct.sum_tmul, show ∀ g, U.ρ g v = v from hv]
    refine ⟨eq, ?_⟩
    rw [← eq]
    intro g
    change TensorProduct.tmul k (W.ρ g (∑ q : H ⧸ S, W.ρ (s q) u)) (U.ρ g v) = _
    rw [hv g, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm g : Equiv.Perm (H ⧸ S)) _ _ ?_
    intro q
    let a := s (g • q)
    have ha : a⁻¹ * (g * s q) ∈ S := by
      apply QuotientGroup.eq.mp
      change (QuotientGroup.mk (s (g • q)) : H ⧸ S) = g • (QuotientGroup.mk (s q) : H ⧸ S)
      rw [hs, hs]
    have hu' : W.ρ (a⁻¹ * (g * s q)) u = u := hu ⟨_, ha⟩
    simpa [a] using congrArg (W.ρ a) hu'
