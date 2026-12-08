import OMAStatements.S_mo_357196
import Mathlib

-- Problem: mo-357196
-- Upstream: https://mathoverflow.net/questions/357196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux357196

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_357196

universe u

instance mapFinal {X Y : TopCat.{u}} (f : X ⟶ Y) : (TopologicalSpace.Opens.map f).Final where
  out d := by
    let t : StructuredArrow d (TopologicalSpace.Opens.map f) :=
      StructuredArrow.mk (Y := ⊤) (homOfLE (by intro x _; trivial))
    have : Nonempty (StructuredArrow d (TopologicalSpace.Opens.map f)) := ⟨t⟩
    have key : ∀ j : StructuredArrow d (TopologicalSpace.Opens.map f), Zigzag j t := fun j =>
      Zigzag.of_hom (StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
    exact zigzag_isConnected fun j₁ j₂ => (key j₁).trans (zigzag_symm.symm _ _ (key j₂))

set_option backward.isDefEq.respectTransparency.types false in
noncomputable def pullbackFree {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Type u) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free (R := Y.ringCatSheaf) I) ≅
      SheafOfModules.free (R := X.ringCatSheaf) I :=
  letI : (SheafOfModules.pushforward (Scheme.Hom.toRingCatSheafHom f)).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I

noncomputable def pb2 {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (M : Z.Modules) : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ (Scheme.Modules.pullback h).obj M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr e).app M

noncomputable def pbId {X : Scheme.{u}} {f : X ⟶ X} (e : f = 𝟙 X)
    (M : X.Modules) : (Scheme.Modules.pullback f).obj M ≅ M :=
  (Scheme.Modules.pullbackCongr e).app M ≪≫ (Scheme.Modules.pullbackId X).app M

noncomputable def resPb {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) :
    M.restrict f ≅ (Scheme.Modules.pullback f).obj M := (Scheme.Modules.restrictFunctorIsoPullback f).app M

/-- vector bundle, pullback form -/
def IsVB {Y : Scheme.{u}} (M : Y.Modules) : Prop :=
  ∀ y : Y, ∃ (U : Y.Opens) (r : ℕ), y ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.free
      (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r)))

lemma isVB_iff {Y : Scheme.{u}} (M : Y.Modules) : IsVectorBundle M ↔ IsVB M := by
  constructor
  · intro h y
    obtain ⟨U, r, hy, ⟨e⟩⟩ := h y
    exact ⟨U, r, hy, ⟨(resPb U.ι M).symm ≪≫ e⟩⟩
  · intro h y
    obtain ⟨U, r, hy, ⟨e⟩⟩ := h y
    exact ⟨U, r, hy, ⟨(resPb U.ι M) ≪≫ e⟩⟩

lemma isVB_shrink {Y : Scheme.{u}} (M : Y.Modules) {U W : Y.Opens} (hWU : W ≤ U) {r : ℕ}
    (e : (Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.free
      (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r))) :
    Nonempty ((Scheme.Modules.pullback W.ι).obj M ≅ SheafOfModules.free
      (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin r))) :=
  ⟨(pb2 (Y.homOfLE_ι hWU) M).symm ≪≫ (Scheme.Modules.pullback (Y.homOfLE hWU)).mapIso e ≪≫
    pullbackFree _ _⟩

lemma isVB_iso {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N) (h : IsVB M) : IsVB N := by
  intro y
  obtain ⟨U, r, hy, ⟨e'⟩⟩ := h y
  exact ⟨U, r, hy, ⟨(Scheme.Modules.pullback U.ι).mapIso e.symm ≪≫ e'⟩⟩

lemma isVB_pullback {Z Y : Scheme.{u}} (g : Z ⟶ Y) {M : Y.Modules} (h : IsVB M) :
    IsVB ((Scheme.Modules.pullback g).obj M) := by
  intro z
  obtain ⟨U, r, hy, ⟨e⟩⟩ := h (g z)
  refine ⟨g ⁻¹ᵁ U, r, hy, ⟨?_⟩⟩
  exact pb2 rfl M ≪≫ (pb2 (morphismRestrict_ι g U) M).symm ≪≫
    (Scheme.Modules.pullback (g ∣_ U)).mapIso e ≪≫ pullbackFree _ _

noncomputable abbrev freeM (Y : Scheme.{u}) (r : ℕ) : Y.Modules :=
  SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin r))

noncomputable def freeAdd {Y : Scheme.{u}} (r₁ r₂ : ℕ) :
    freeM Y r₁ ⊞ freeM Y r₂ ≅ freeM Y (r₁ + r₂) :=
  biprod.isoCoprod _ _ ≪≫ SheafOfModules.freeSumIso _ _ ≪≫
    (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso
      (Equiv.toIso ((Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
        (finSumFinEquiv.trans Equiv.ulift.symm)))

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
lemma isVB_biprod {Y : Scheme.{u}} {M N : Y.Modules} (hM : IsVB M) (hN : IsVB N) :
    IsVB (M ⊞ N) := by
  intro y
  obtain ⟨U₁, r₁, hy₁, ⟨e₁⟩⟩ := hM y
  obtain ⟨U₂, r₂, hy₂, ⟨e₂⟩⟩ := hN y
  obtain ⟨e₁'⟩ := isVB_shrink M (inf_le_left : U₁ ⊓ U₂ ≤ U₁) e₁
  obtain ⟨e₂'⟩ := isVB_shrink N (inf_le_right : U₁ ⊓ U₂ ≤ U₂) e₂
  have f₁ : (Scheme.Modules.pullback (U₁ ⊓ U₂).ι).obj M ≅ freeM _ r₁ := e₁'
  have f₂ : (Scheme.Modules.pullback (U₁ ⊓ U₂).ι).obj N ≅ freeM _ r₂ := e₂'
  exact ⟨U₁ ⊓ U₂, r₁ + r₂, ⟨hy₁, hy₂⟩,
    ⟨(Scheme.Modules.pullback (U₁ ⊓ U₂).ι).mapBiprod M N ≪≫ biprod.mapIso f₁ f₂ ≪≫
      freeAdd r₁ r₂⟩⟩

open AffineSpace

noncomputable def m₁ (X : Scheme.{u}) : AffineLine (AffineLine X) ⟶ AffineLine X :=
  homOfVector ((AffineLine (AffineLine X) ↘ AffineLine X) ≫ (AffineLine X ↘ X))
    (fun i => (1 - coord (AffineLine X) i) *
      (AffineLine (AffineLine X) ↘ AffineLine X).appTop (coord X i))

noncomputable def m₂ (X : Scheme.{u}) : AffineLine (AffineLine X) ⟶ AffineLine X :=
  homOfVector ((AffineLine (AffineLine X) ↘ AffineLine X) ≫ (AffineLine X ↘ X))
    (fun i => coord (AffineLine X) i *
      (AffineLine (AffineLine X) ↘ AffineLine X).appTop (coord X i))

lemma endpoint_over (Y : Scheme.{u}) (e : ℕ) : endpoint Y e ≫ (AffineLine Y ↘ Y) = 𝟙 Y :=
  homOfVector_over _ _

lemma endpoint_coord (Y : Scheme.{u}) (e : ℕ) (i) :
    (endpoint Y e).appTop (coord Y i) = (e : Γ(Y, ⊤)) :=
  homOfVector_appTop_coord _ _ _

lemma j_m₁ (X : Scheme.{u}) (e : ℕ) (i) :
    (endpoint (AffineLine X) e ≫ m₁ X).appTop (coord X i) = (1 - (e : Γ(AffineLine X, ⊤))) * coord X i := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, m₁, homOfVector_appTop_coord, map_mul,
    map_sub, map_one, endpoint_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    endpoint_over]
  simp

lemma j_m₂ (X : Scheme.{u}) (e : ℕ) (i) :
    (endpoint (AffineLine X) e ≫ m₂ X).appTop (coord X i) = (e : Γ(AffineLine X, ⊤)) * coord X i := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, m₂, homOfVector_appTop_coord, map_mul,
    endpoint_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    endpoint_over]
  simp

lemma j_m_over (X : Scheme.{u}) (e : ℕ) :
    (endpoint (AffineLine X) e ≫ m₁ X) ≫ (AffineLine X ↘ X) = (AffineLine X ↘ X) ∧
    (endpoint (AffineLine X) e ≫ m₂ X) ≫ (AffineLine X ↘ X) = (AffineLine X ↘ X) := by
  constructor
  · rw [Category.assoc, m₁, homOfVector_over, ← Category.assoc, endpoint_over, Category.id_comp]
  · rw [Category.assoc, m₂, homOfVector_over, ← Category.assoc, endpoint_over, Category.id_comp]

lemma j0m1 (X : Scheme.{u}) : endpoint (AffineLine X) 0 ≫ m₁ X = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · rw [(j_m_over X 0).1, Category.id_comp]
  · intro i; rw [j_m₁]; simp

lemma j1m2 (X : Scheme.{u}) : endpoint (AffineLine X) 1 ≫ m₂ X = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · rw [(j_m_over X 1).2, Category.id_comp]
  · intro i; rw [j_m₂]; simp

lemma pi_i0 (X : Scheme.{u}) (i) :
    ((AffineLine X ↘ X) ≫ endpoint X 0).appTop (coord X i) = 0 := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, endpoint_coord]; simp

lemma j0m2 (X : Scheme.{u}) :
    endpoint (AffineLine X) 0 ≫ m₂ X = (AffineLine X ↘ X) ≫ endpoint X 0 := by
  apply AffineSpace.hom_ext
  · rw [(j_m_over X 0).2, Category.assoc, endpoint_over, Category.comp_id]
  · intro i; rw [j_m₂, pi_i0]; simp

lemma j1m1 (X : Scheme.{u}) :
    endpoint (AffineLine X) 1 ≫ m₁ X = (AffineLine X ↘ X) ≫ endpoint X 0 := by
  apply AffineSpace.hom_ext
  · rw [(j_m_over X 1).1, Category.assoc, endpoint_over, Category.comp_id]
  · intro i; rw [j_m₁, pi_i0]; simp

end OMA.Aux357196

attribute [local instance] CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts in
open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_357196 OMA.Aux357196 AffineSpace in
theorem OMA.solution : type_of% @OMA.S_mo_357196.main := by
  intro k _ _ X f _ _ _ V₁ V₂ hV₁ hV₂ ⟨h₀⟩ _
  rw [isVB_iff] at hV₁ hV₂
  let π : AffineLine X ⟶ X := AffineLine X ↘ X
  let K : (AffineLine X).Modules :=
    (Scheme.Modules.pullback π).obj ((Scheme.Modules.pullback (endpoint X 0)).obj V₁)
  let A : (AffineLine (AffineLine X)).Modules := (Scheme.Modules.pullback (m₁ X)).obj V₁
  let B : (AffineLine (AffineLine X)).Modules := (Scheme.Modules.pullback (m₂ X)).obj V₂
  have hK : IsVB K := isVB_pullback _ (isVB_pullback _ hV₁)
  refine ⟨K, A ⊞ B, (isVB_iff _).2 hK, (isVB_iff _).2
    (isVB_biprod (isVB_pullback _ hV₁) (isVB_pullback _ hV₂)), ⟨?_⟩, ⟨?_⟩⟩
  · exact (Scheme.Modules.pullback (endpoint (AffineLine X) 0)).mapBiprod A B ≪≫
      biprod.mapIso (pb2 (j0m1 X) V₁ ≪≫ pbId rfl V₁)
        (pb2 (j0m2 X) V₂ ≪≫ (pb2 rfl V₂).symm ≪≫ (Scheme.Modules.pullback π).mapIso h₀.symm)
  · exact (Scheme.Modules.pullback (endpoint (AffineLine X) 1)).mapBiprod A B ≪≫
      biprod.mapIso (pb2 (j1m1 X) V₁ ≪≫ (pb2 rfl V₁).symm) (pb2 (j1m2 X) V₂ ≪≫ pbId rfl V₂) ≪≫
      biprod.braiding _ _

