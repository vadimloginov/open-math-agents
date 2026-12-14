import OMAStatements.S_mo_323128
import Mathlib

-- Problem: mo-323128
-- Upstream: https://mathoverflow.net/questions/323128
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.Aux_mo_323128

universe a b c
variable {C : Type a} [Category.{b} C] [Abelian C]

open HomologicalComplex CochainComplex Category in
lemma factor {I : C} {L : CochainComplex C ℤ} {i : ℤ}
    (ι : (single C (ComplexShape.up ℤ) i).obj I ⟶ L) [L.IsStrictlyGE i] [QuasiIsoAt ι i] :
    ∃ (Y : C) (f : I ⟶ Y), Mono f ∧ ∃ (p : L ⟶ (single C (ComplexShape.up ℤ) i).obj Y),
      ι ≫ p = (single C (ComplexShape.up ℤ) i).map f := by
  let e := L.pOpcyclesIso (i - 1) i (by simp)
    ((L.isZero_of_isStrictlyGE i (i - 1) (by simp)).eq_of_src _ _)
  let α := (singleObjHomologySelfIso _ _ _).inv ≫ homologyMap ι i ≫ L.homologyι i ≫ e.inv
  have he : ι.f i = (singleObjXSelf (ComplexShape.up ℤ) i I).hom ≫ α := by
    rw [← cancel_mono e.hom]
    dsimp [α, e]
    rw [assoc, assoc, assoc, assoc, Iso.inv_hom_id, comp_id, homologyι_naturality]
    rw [singleObjHomologySelfIso_inv_homologyι_assoc,
      ← pOpcycles_singleObjOpcyclesSelfIso_inv_assoc, Iso.inv_hom_id_assoc, p_opcyclesMap]
    rfl
  refine ⟨_, α, by unfold α; infer_instance, mkHomToSingle (𝟙 (L.X i)) ?_, ?_⟩
  · rintro j rfl
    apply (L.isZero_of_isStrictlyGE (j + 1) j (by simp)).eq_of_src
  · apply HomologicalComplex.to_single_hom_ext
    rw [comp_f, mkHomToSingle_f, he, id_comp]
    simp [single_map_f_self]

open DerivedCategory in
lemma kill {I : C} [HasDerivedCategory.{c} C]
    {K : CochainComplex C ℤ} {i : ℤ}
    (φ : Q.obj K ⟶ Q.obj ((CochainComplex.singleFunctor C i).obj I))
    (n : ℤ) (hn : i < n) [K.IsStrictlyGE n] :
    ∃ (Y : C) (f : I ⟶ Y), Mono f ∧ φ ≫ Q.map ((CochainComplex.singleFunctor C i).map f) = 0 := by
  obtain ⟨L, _, g, ι, h, rfl⟩ := left_fac_of_isStrictlyGE φ i
  have hq := h
  rw [isIso_Q_map_iff_quasiIso] at hq
  have hi : QuasiIsoAt ι i := inferInstance
  obtain ⟨Y, f, hf, p, hp⟩ := @factor C _ _ I L i ι inferInstance hi
  change L ⟶ (CochainComplex.singleFunctor C i).obj Y at p
  refine ⟨Y, f, hf, ?_⟩
  have h₂ : g ≫ p = 0 := by
    apply HomologicalComplex.to_single_hom_ext
    apply (K.isZero_of_isStrictlyGE n i hn).eq_of_src
  change ι ≫ p = (CochainComplex.singleFunctor C i).map f at hp
  rw [← hp, Q.map_comp, Category.assoc, IsIso.inv_hom_id_assoc, ← Q.map_comp, h₂, Q.map_zero]

open DerivedCategory in
lemma efface [HasExt.{c} C] {X I : C} {n : ℕ} (x : Ext X I (n+1)) :
    ∃ (Y : C) (f : I ⟶ Y), Mono f ∧ x.comp (Ext.mk₀ f) rfl = 0 := by
  let K := (CochainComplex.singleFunctor C 0).obj X
  have := K.isStrictlyGE_of_ge (-n) 0 (by lia)
  let := HasDerivedCategory.standard C
  let e := (singleFunctors C).shiftIso (n + 1) (-(n + 1)) 0 (by lia)
  obtain ⟨Y, f, hf, he⟩ := kill (K := K) (I := I) (i := -(n+1))
    (x.hom ≫ e.hom.app I) (-n) (by lia)
  refine ⟨Y, f, hf, Ext.ext ?_⟩
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Ext.zero_hom]
  apply (cancel_mono (e.hom.app Y)).mp
  rw [Category.assoc, Limits.zero_comp]
  exact (congrArg (fun z => x.hom ≫ z) (e.hom.naturality f)).trans
    ((Category.assoc _ _ _).symm.trans he)

end OMA.Aux_mo_323128

open OMA.Aux_mo_323128

theorem OMA.solution : type_of% @OMA.S_mo_323128.main := by
  intro C D _ _ J K _ _ _ _ f _ L _ _ _ _ γ hγ
  let A := (constantSheaf K AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  let a := γ A (Ext.mk₀ (𝟙 A))
  let : L.Additive := Functor.additive_of_preserves_binary_products L
  let φ : ∀ (n : ℕ) (F : Sheaf K AddCommGrpCat), F.H n →+ (L.obj F).H n :=
    fun n F => (a.precomp (L.obj F) (zero_add n)).comp (L.mapExtAddHom A F n)
  have he (n : ℕ) (F : Sheaf K AddCommGrpCat) (x : F.H n) :
      φ n F x = a.comp (x.mapExactFunctor L) (zero_add n) := rfl
  have hz : φ 0 = γ := by
    funext F
    apply AddMonoidHom.ext
    intro x
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective A F).2 x
    rw [he, Ext.mapExactFunctor_mk₀]
    exact ((congrArg (γ F) (Ext.mk₀_id_comp (Ext.mk₀ g))).symm.trans
      (hγ g (Ext.mk₀ (𝟙 A)))).symm
  have hd (n : ℕ) (S : ShortComplex (Sheaf K AddCommGrpCat))
      (h : S.ShortExact) (x : S.X₃.H n) :
      φ (n + 1) S.X₁ (x.comp h.extClass rfl) =
        (φ n S.X₃ x).comp (h.map_of_exact L).extClass rfl := by
    rw [he, he, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by simp)).symm
  refine ⟨φ, ⟨hz, ?_, hd⟩, ?_⟩
  · intro n F G g x
    rw [he, he, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by simp)).symm
  · rintro ψ ⟨h0, _, hδ⟩
    funext n F
    apply AddMonoidHom.ext
    intro x
    induction n generalizing F with
    | zero => rw [h0, hz]
    | succ n ih =>
      obtain ⟨Y, i, hi, hx⟩ := efface x
      let S := ShortComplex.mk _ _ (cokernel.condition i)
      have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
      obtain ⟨z, hz'⟩ := Ext.covariant_sequence_exact₁ A hs x hx (n₀ := n) rfl
      rw [← hz', hδ n S hs, hd n S hs, ih]
