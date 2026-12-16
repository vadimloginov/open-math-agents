import OMAStatements.S_mo_394098
import Mathlib

-- Problem: mo-394098
-- Upstream: https://mathoverflow.net/questions/394098
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits

namespace MO394098

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-- All pullback functors are left adjoints. -/
def LP (C : Type u) [Category.{v} C] [HasPullbacks C] : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (Over.pullback f).IsLeftAdjoint

lemma transport {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
    (Ex : A ≌ A') (Ey : B ≌ B') {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    {F' : A' ⥤ B'} {G' : B' ⥤ A'} (adj' : F' ⊣ G')
    (i : F ⋙ Ey.functor ≅ Ex.functor ⋙ F') (h : G'.IsLeftAdjoint) : G.IsLeftAdjoint := by
  have a1 : (Ex.functor ⋙ F') ⋙ Ey.inverse ⊣ Ey.functor ⋙ G' ⋙ Ex.inverse :=
    (Ex.toAdjunction.comp adj').comp Ey.symm.toAdjunction
  have i1 : F ≅ (Ex.functor ⋙ F') ⋙ Ey.inverse :=
    (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F Ey.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i Ey.inverse
  have i2 : G ≅ Ey.functor ⋙ G' ⋙ Ex.inverse := adj.rightAdjointUniq (a1.ofNatIsoLeft i1.symm)
  exact Functor.isLeftAdjoint_of_iso i2.symm

lemma LP.equiv {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {D : Type u₂} [Category.{v₂} D]
    [HasPullbacks D] (e : C ≌ D) (h : LP C) : LP D := by
  intro X Y f
  refine transport (Over.postEquiv X e.symm) (Over.postEquiv Y e.symm) (Over.mapPullbackAdj f)
    (Over.mapPullbackAdj (e.symm.functor.map f)) ?_ (h _)
  exact NatIso.ofComponents (fun A => Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ e.inverse.map A.hom ≫ e.inverse.map f = e.inverse.map (A.hom ≫ f)
      rw [Category.id_comp, Functor.map_comp])) (by
      intro A B g
      ext
      change e.inverse.map g.left ≫ 𝟙 _ = 𝟙 _ ≫ e.inverse.map g.left
      rw [Category.id_comp, Category.comp_id])

lemma LP.over {C : Type u} [Category.{v} C] [HasPullbacks C] (h : LP C) (B : C) :
    LP (Over B) := by
  intro X Y f
  exact transport X.iteratedSliceEquiv Y.iteratedSliceEquiv (Over.mapPullbackAdj f)
    (Over.mapPullbackAdj f.left) (Over.iteratedSliceForwardNaturalityIso f).symm (h _)

/-- The two products agree. -/
noncomputable def prodIso {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
    [HasBinaryProducts D] (A : D) :
    prod.functor.obj A ≅ MonoidalCategory.tensorLeft A :=
  NatIso.ofComponents (fun Z => (prodIsProd A Z).conePointUniqueUpToIso
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct A Z)) (by
    intro Z W f
    apply CartesianMonoidalCategory.hom_ext
    · have h1 := (prodIsProd A Z).conePointUniqueUpToIso_hom_comp
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct A Z) ⟨WalkingPair.left⟩
      have h2 := (prodIsProd A W).conePointUniqueUpToIso_hom_comp
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct A W) ⟨WalkingPair.left⟩
      dsimp at h1 h2 ⊢
      simp only [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc]
      exact (congrArg (prod.map (𝟙 A) f ≫ ·) h2).trans
        ((prod.map_fst _ _).trans ((Category.comp_id _).trans h1.symm))
    · have h1 := (prodIsProd A Z).conePointUniqueUpToIso_hom_comp
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct A Z) ⟨WalkingPair.right⟩
      have h2 := (prodIsProd A W).conePointUniqueUpToIso_hom_comp
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct A W) ⟨WalkingPair.right⟩
      dsimp at h1 h2 ⊢
      simp only [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
      exact (congrArg (prod.map (𝟙 A) f ≫ ·) h2).trans
        ((prod.map_snd _ _).trans ((congrArg (· ≫ f) h1.symm).trans (Category.assoc _ _ _))))

lemma lcc_iff (C : Type u) [Category.{v} C] [HasPullbacks C] :
    OMA.S_mo_394098.LocallyCartesianClosed C ↔ LP C := by
  letI cp : ChosenPullbacks C := fun f => ChosenPullbacksAlong.ofHasPullbacksAlong f
  letI (X : C) : CartesianMonoidalCategory (Over X) := ChosenPullbacksAlong.cartesianMonoidalCategoryOver X
  letI (X : C) : BraidedCategory (Over X) := .ofCartesianMonoidalCategory
  letI (X : C) : HasBinaryProducts (Over X) :=
    Over.ConstructProducts.over_binaryProduct_of_pullback
  constructor
  · intro h X Y f
    have h1 : (prod.functor.obj (Over.mk f)).IsLeftAdjoint := h Y (Over.mk f)
    have h2 : (MonoidalCategory.tensorLeft (Over.mk f)).IsLeftAdjoint :=
      Functor.isLeftAdjoint_of_iso (prodIso (Over.mk f))
    letI : Closed (Over.mk f) := ⟨_, Adjunction.ofIsLeftAdjoint _⟩
    letI : ChosenPullbacks (Over Y) := fun f => ChosenPullbacksAlong.ofHasPullbacksAlong f
    have h3 : (toOver (Over.mk f)).IsLeftAdjoint :=
      (Over.toOverSectionsAdj (Over.mk f)).isLeftAdjoint
    have h4 : (Over.mk f).iteratedSliceForward.IsLeftAdjoint :=
      (Over.mk f).iteratedSliceEquiv.toAdjunction.isLeftAdjoint
    have h5 := Functor.isLeftAdjoint_of_iso (toOverIteratedSliceForwardIsoPullback f)
    exact h5
  · intro h X A
    have h1 : (Over.pullback A.hom).IsLeftAdjoint := h _
    have h2 : (Over.pullback A.hom ⋙ Over.map A.hom).IsLeftAdjoint := inferInstance
    have i : Over.pullback A.hom ⋙ Over.map A.hom ≅ MonoidalCategory.tensorRight A :=
      NatIso.ofComponents (fun Z => Iso.refl _) (by
        intro Z W f
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        apply CartesianMonoidalCategory.hom_ext
        · refine Eq.trans ?_ (CartesianMonoidalCategory.whiskerRight_fst f A).symm
          exact (Over.mapPullbackAdj A.hom).counit.naturality f
        · refine Eq.trans ?_ (CartesianMonoidalCategory.whiskerRight_snd f A).symm
          ext
          exact Over.w ((Over.pullback A.hom).map f))
    have j : MonoidalCategory.tensorRight A ≅ MonoidalCategory.tensorLeft A :=
      NatIso.ofComponents (fun Z => BraidedCategory.braiding Z A) (by intros; simp)
    exact Functor.isLeftAdjoint_of_iso (i ≪≫ j ≪≫ (prodIso A).symm)

/-- Elementary topos. -/
def Topos (D : Type u) [Category.{v} D] : Prop :=
  ∃ _ : HasFiniteLimits D, LP D ∧ HasSubobjectClassifier D

lemma cotopos_iff (C : Type u) [Category.{v} C] :
    OMA.S_mo_394098.ElementaryCotopos C ↔ Topos Cᵒᵖ := by
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, (lcc_iff _).1 h1, h2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, (lcc_iff _).2 h1, h2⟩

lemma Topos.equiv {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (h : Topos C) : Topos D := by
  obtain ⟨h, h1, ⟨⟨c⟩⟩⟩ := h
  have : HasFiniteLimits D :=
    ⟨fun J _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  exact ⟨this, h1.equiv e, ⟨⟨c.ofEquivalence e⟩⟩⟩

section Slice
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] (c : Subobject.Classifier C) (B : C)

lemma baseSq : IsPullback (prod.lift (c.χ₀ B ≫ c.truth) (𝟙 B)) (c.χ₀ B)
    (prod.fst : c.Ω ⨯ B ⟶ c.Ω) c.truth :=
  ⟨⟨prod.lift_fst _ _⟩,⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ prod.snd)
    (fun s => by
      apply Limits.prod.hom_ext
      · have e1 : (s.fst ≫ prod.snd) ≫ c.χ₀ B = s.snd := Subsingleton.elim _ _
        rw [Category.assoc, prod.lift_fst, ← Category.assoc, e1]
        exact s.condition.symm
      · rw [Category.assoc, prod.lift_snd, Category.comp_id])
    (fun s => Subsingleton.elim _ _)
    (fun s m h1 _ => by rw [← h1, Category.assoc, prod.lift_snd, Category.comp_id])⟩⟩

lemma sliceSq {U X : C} (m : U ⟶ X) [Mono m] (x : X ⟶ B) (u : U ⟶ B) (hu : m ≫ x = u) :
    IsPullback m u (prod.lift (c.χ m) x) (prod.lift (c.χ₀ B ≫ c.truth) (𝟙 B)) := by
  have h := c.isPullback m
  have e1 : u ≫ c.χ₀ B = c.χ₀ U := Subsingleton.elim _ _
  refine IsPullback.of_bot (v₂₁ := c.χ₀ B) (v₂₂ := (prod.fst : c.Ω ⨯ B ⟶ c.Ω))
    (h₃₁ := c.truth) ?_ ?_ (baseSq c B)
  · rw [e1, prod.lift_fst]
    exact h
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst, h.w, ← Category.assoc, e1]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, hu, Category.comp_id]

lemma sliceUniq {U X : C} (m : U ⟶ X) [Mono m] (x : X ⟶ B) (u : U ⟶ B) (y : X ⟶ c.Ω ⨯ B)
    (hy : y ≫ prod.snd = x)
    (h : IsPullback m u y (prod.lift (c.χ₀ B ≫ c.truth) (𝟙 B))) : y = prod.lift (c.χ m) x := by
  have h2 := c.uniq m (h.paste_vert (baseSq c B))
  apply Limits.prod.hom_ext
  · rw [h2, prod.lift_fst]
  · rw [hy, prod.lift_snd]

include c in
lemma sliceClassifier : HasSubobjectClassifier (Over B) := by
  refine ⟨⟨Subobject.Classifier.mkOfTerminalΩ₀ (Over.mk (𝟙 B)) Over.mkIdTerminal
    (Over.mk (prod.snd : c.Ω ⨯ B ⟶ B))
    (Over.homMk (prod.lift (c.χ₀ B ≫ c.truth) (𝟙 B)) (prod.lift_snd _ _))
    (fun {U X} m _ => Over.homMk (prod.lift (c.χ m.left) X.hom) (prod.lift_snd _ _)) ?_ ?_⟩⟩
  · intro U X m _
    have hu : m.left ≫ X.hom = (Over.mkIdTerminal.from U).left :=
      (Over.w m).trans ((Over.w (Over.mkIdTerminal.from U)).symm.trans (Category.comp_id _))
    have h := sliceSq c B m.left X.hom _ hu
    exact IsPullback.of_map (Over.forget B) (by ext; exact h.w) h
  · intro U X m _ χ' h
    ext
    exact sliceUniq c B m.left X.hom _ χ'.left (Over.w χ') (h.map (Over.forget B))

end Slice

lemma Topos.over {C : Type u} [Category.{v} C] (h : Topos C) (B : C) : Topos (Over B) := by
  obtain ⟨h, h1, ⟨⟨c⟩⟩⟩ := h
  exact ⟨inferInstance, h1.over B, sliceClassifier c B⟩

lemma strict {D : Type u} [Category.{v} D] [HasPullbacks D] (h : LP D) {A I : D}
    (hI : IsInitial I) (f : A ⟶ I) : IsIso f := by
  have h1 : (Over.pullback f).IsLeftAdjoint := h f
  have h2 : (Over.pullback f ⋙ Over.map f).IsLeftAdjoint := inferInstance
  have t : IsInitial (Over.mk (𝟙 I)) := IsInitial.ofUniqueHom
    (fun Z => Over.homMk (hI.to _) (hI.hom_ext _ _)) (fun Z m => by ext; exact hI.hom_ext _ _)
  have t2 := t.isInitialObj (Over.pullback f ⋙ Over.map f)
  have h3 : IsIso (t2.to (Over.mk (𝟙 I))) := (t2.uniqueUpToIso t).isIso_hom
  have h4 : IsIso (t2.to (Over.mk (𝟙 I))).left :=
    inferInstanceAs (IsIso ((Over.forget I).map (t2.to (Over.mk (𝟙 I)))))
  have h5 := Over.w (t2.to (Over.mk (𝟙 I)))
  have h6 : (t2.to (Over.mk (𝟙 I))).left = pullback.snd (𝟙 I) f ≫ f := by simpa using h5
  rw [h6] at h4
  exact IsIso.of_isIso_comp_left (pullback.snd (𝟙 I) f) f

lemma const_not_iso (f : Bool ⟶ (PUnit : Type)) : ¬ IsIso f := by
  intro h
  have := ((isIso_iff_bijective f).1 h).1 (Subsingleton.elim (f true) (f false))
  simp at this

lemma const_not_iso' (f : (PUnit : Type) ⟶ Bool) : ¬ IsIso f := by
  intro h
  exact const_not_iso (inv f) inferInstance

section TypeLCC
variable {X Y : Type} (f : X ⟶ Y)

/-- Dependent product. -/
abbrev R (B : Over X) : Type :=
  Σ y : Y, {s : {x : X // f x = y} → B.left // ∀ x, B.hom (s x) = x.1}

lemma R.ext' {B : Over X} {q q' : R f B} (h : q.1 = q'.1)
    (h2 : ∀ x h h', q.2.1 ⟨x, h⟩ = q'.2.1 ⟨x, h'⟩) : q = q' := by
  obtain ⟨y, s, hs⟩ := q
  obtain ⟨y', s', hs'⟩ := q'
  obtain rfl : y = y' := h
  have : s = s' := by
    funext x
    exact h2 x.1 x.2 x.2
  subst this
  rfl

lemma R.app_congr {B : Over X} {q q' : R f B} (e : q = q') (x x' : X) (e' : x = x') (h h') :
    q.2.1 ⟨x, h⟩ = q'.2.1 ⟨x', h'⟩ := by
  subst e; subst e'; rfl

/-- Points of a pullback. -/
noncomputable def pt {A : Over Y} (a : A.left) (x : X) (h : A.hom a = f x) :
    (pullback A.hom f : Type) := (Types.pullbackIsoPullback A.hom f).inv ⟨(a, x), h⟩

lemma pt_fst {A : Over Y} (a : A.left) (x : X) (h : A.hom a = f x) :
    pullback.fst A.hom f (pt f a x h) = a := by
  simp [pt]

lemma pt_snd {A : Over Y} (a : A.left) (x : X) (h : A.hom a = f x) :
    pullback.snd A.hom f (pt f a x h) = x := by
  simp [pt]

lemma pb_ext {A : Over Y} {p q : (pullback A.hom f : Type)}
    (h1 : pullback.fst A.hom f p = pullback.fst A.hom f q)
    (h2 : pullback.snd A.hom f p = pullback.snd A.hom f q) : p = q :=
  Types.ext_of_isPullback (IsPullback.of_hasPullback A.hom f) h1 h2

lemma over_w {Z : Type} {A B : Over Z} (u : A ⟶ B) (a : A.left) : B.hom (u.left a) = A.hom a :=
  types_congr_hom (Over.w u) a

/-- Object part of the right adjoint. -/
abbrev Robj (B : Over X) : Over Y := Over.mk (TypeCat.ofHom (fun p : R f B => p.1))

/-- Transpose. -/
noncomputable def e (A : Over Y) (B : Over X) :
    ((Over.pullback f).obj A ⟶ B) ≃ (A ⟶ Robj f B) where
  toFun u := Over.homMk (TypeCat.ofHom (fun a => (⟨A.hom a,
    fun x => u.left (pt f a x.1 x.2.symm),
    fun x => (over_w u _).trans (pt_snd f a x.1 x.2.symm)⟩ : R f B))) rfl
  invFun v := Over.homMk (TypeCat.ofHom (fun p : (pullback A.hom f : Type) =>
    (show R f B from v.left (pullback.fst A.hom f p)).2.1 ⟨pullback.snd A.hom f p,
      (types_congr_hom (pullback.condition (f := A.hom) (g := f)) p).symm.trans
        (over_w v _).symm⟩)) (by
      ext p
      exact (show R f B from v.left (pullback.fst A.hom f p)).2.2 _)
  left_inv u := by
    ext p
    change u.left _ = u.left _
    congr 1
    exact pb_ext f (pt_fst ..) (pt_snd ..)
  right_inv v := by
    ext a
    refine R.ext' f (over_w v a).symm ?_
    intro x h h'
    exact R.app_congr f (congrArg (fun z => v.left z) (pt_fst ..)) _ _ (pt_snd ..) _ _

lemma LP_type : LP Type := by
  intro X Y f
  refine (Adjunction.adjunctionOfEquivRight (e f) ?_).isLeftAdjoint
  intro A' A B g u
  ext a
  refine R.ext' f (over_w g a).symm ?_
  intro x h h'
  change u.left (((Over.pullback f).map g).left _) = u.left _
  congr 1
  apply pb_ext f
  · refine Eq.trans ?_ (pt_fst ..).symm
    have : ((Over.pullback f).map g).left ≫ pullback.fst A.hom f
      = pullback.fst A'.hom f ≫ g.left := pullback.lift_fst _ _ _
    refine (types_congr_hom this _).trans ?_
    exact congrArg (fun z => g.left z) (pt_fst ..)
  · refine Eq.trans ?_ (pt_snd ..).symm
    have : ((Over.pullback f).map g).left ≫ pullback.snd A.hom f
      = pullback.snd A'.hom f := pullback.lift_snd _ _ _
    exact (types_congr_hom this _).trans (pt_snd ..)

end TypeLCC

lemma classifier_type : HasSubobjectClassifier Type := by
  refine ⟨⟨Subobject.Classifier.mkOfTerminalΩ₀ PUnit Types.isTerminalPUnit Prop
    (TypeCat.ofHom (fun _ => True))
    (fun {U X} m _ => TypeCat.ofHom (fun x => ∃ u, m u = x)) ?_ ?_⟩⟩
  · intro U X m hm
    have hi := (mono_iff_injective m).1 hm
    refine ⟨⟨by ext u; simp⟩, ⟨(PullbackCone.isLimitEquivBijective _).symm ⟨?_, ?_⟩⟩⟩
    · intro a b h
      exact hi (congrArg (fun p => p.1.1) h)
    · rintro ⟨⟨x, y⟩, h⟩
      have h' : ∃ u, m u = x := (iff_of_eq h).2 trivial
      obtain ⟨u, rfl⟩ := h'
      exact ⟨u, Subtype.ext (Prod.ext rfl rfl)⟩
  · intro U X m hm χ' h
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, _⟩ := Types.exists_of_isPullback h x PUnit.unit (eq_true hx)
      exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      exact of_eq_true (types_congr_hom h.w u)

lemma topos_type : Topos Type := ⟨inferInstance, LP_type, classifier_type⟩

lemma isRightAdjoint_iff {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (G : A ⥤ B) : (∃ L : B ⥤ A, Nonempty (L ⊣ G)) ↔ G.op.IsLeftAdjoint := by
  constructor
  · rintro ⟨L, ⟨a⟩⟩
    exact a.op.isLeftAdjoint
  · rintro ⟨R, ⟨a⟩⟩
    exact ⟨R.unop, ⟨a.unop⟩⟩

lemma part1 (C : Type u) [Category.{v} C] [HasPushouts C] : LP Cᵒᵖ ↔
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ L : Under Y ⥤ Under X,
      Nonempty (L ⊣ Under.pushout f) ∧ Nonempty (Under.pushout f ⊣ Under.map f) := by
  have i {X Y : C} (f : X ⟶ Y) : Over.map f.op ⋙ (Over.opEquivOpUnder X).functor ≅
      (Over.opEquivOpUnder Y).functor ⋙ (Under.map f).op := Iso.refl _
  have i' {X Y : C} (f : X ⟶ Y) : (Under.map f).op ⋙ (Over.opEquivOpUnder X).symm.functor ≅
      (Over.opEquivOpUnder Y).symm.functor ⋙ Over.map f.op := Iso.refl _
  constructor
  · intro h X Y f
    obtain ⟨L, hL⟩ := (isRightAdjoint_iff (Under.pushout f)).2
      (transport _ _ (Under.mapPushoutAdj f).op (Over.mapPullbackAdj f.op) (i' f) (h f.op))
    exact ⟨L, hL, ⟨Under.mapPushoutAdj f⟩⟩
  · intro h X Y f
    obtain ⟨L, hL, _⟩ := h f.unop
    exact transport _ _ (Over.mapPullbackAdj f) (Under.mapPushoutAdj f.unop).op (i f.unop)
      ((isRightAdjoint_iff _).1 ⟨L, hL⟩)

lemma not_type : ¬ Topos Typeᵒᵖ := by
  rintro ⟨_, h, _⟩
  have := strict h (initialOpOfTerminal Types.isTerminalPUnit)
    (TypeCat.ofHom (fun _ : (PUnit : Type) => true)).op
  exact const_not_iso' _ ((isIso_op_iff _).1 this)

lemma not_pointed : ¬ Topos (Over (Opposite.op (PUnit : Type)))ᵒᵖ := by
  rintro ⟨_, h, _⟩
  let g : Over.mk (𝟙 (Opposite.op (PUnit : Type))) ⟶
      Over.mk (TypeCat.ofHom (fun _ : (PUnit : Type) => true)).op :=
    Over.homMk (TypeCat.ofHom (fun _ : Bool => (PUnit.unit : PUnit))).op rfl
  have h1 := strict h (initialOpOfTerminal Over.mkIdTerminal) g.op
  have h2 : IsIso g := (isIso_op_iff _).1 h1
  have h3 : IsIso g.left := inferInstanceAs (IsIso ((Over.forget _).map g))
  exact const_not_iso _ ((isIso_op_iff _).1 h3)

end MO394098

theorem OMA.solution : type_of% @OMA.S_mo_394098.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro C _ _
    exact (MO394098.lcc_iff _).trans (MO394098.part1 C)
  · intro C _ h B
    rw [MO394098.cotopos_iff] at h ⊢
    exact (h.over (Opposite.op B)).equiv (Over.opEquivOpUnder B)
  · rw [MO394098.cotopos_iff]
    exact MO394098.topos_type.equiv (opOpEquivalence Type).symm
  · rw [MO394098.cotopos_iff]
    exact MO394098.not_pointed
  · rw [MO394098.cotopos_iff]
    exact MO394098.not_type
