import OMAStatements.S_mo_263737
import Mathlib

-- Problem: mo-263737
-- Upstream: https://mathoverflow.net/questions/263737
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_263737
open OMA.S_mo_263737
variable {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C} {τ : GrothendieckTopology C}

lemma liftCover (hd : IsCoveringDense i τ) {c : C.Obj} (R T : Sieve C c)
    (hr : τ.IsCovering c R)
    (h : ∀ (d : i.D.Obj) (f : C.hHom (i.obj d) c), R.mem f → T.mem f) :
    τ.IsCovering c T := by
  apply τ.covering_trans R T hr
  intro x f hf
  apply τ.covering_trans _ _ (hd x)
  rintro y _ ⟨d,g,k,rfl⟩
  have ht : (pullbackSieve (C.hcomp k g) (pullbackSieve f T)).mem (C.hid y) := by
    change T.mem (C.hcomp f (C.hcomp (C.hcomp k g) (C.hid y)))
    rw [C.hid_right, C.hassoc]
    exact T.closed g (h d _ (R.closed k hf))
  generalize pullbackSieve (C.hcomp k g) (pullbackSieve f T) = U at *
  apply τ.covering_trans _ _ (τ.covering_max y)
  intro z a _
  -- A sieve containing the identity is maximal.
  have he : U = maximalSieve C y := by
    cases U with
    | mk m cl =>
      have hm : @m = fun {_} _ => True := by
        funext w b
        exact propext ⟨fun _ => trivial, fun _ => C.hid_left b ▸ cl b ht⟩
      subst m
      rfl
  rw [he]
  exact τ.covering_pullback a _ (τ.covering_max y)

lemma restrictCover (hd : IsCoveringDense i τ) {d : i.D.Obj}
    (T : Sieve C (i.obj d)) (ht : τ.IsCovering _ T) :
    InducedCovering i τ d (restrictedSieve i T) := by
  apply liftCover hd T _ ht
  intro e f hf
  refine ⟨e, C.hid _, i.preimageH f, ?_, ?_⟩
  · change T.mem (i.mapH (i.preimageH f))
    rwa [i.mapH_preimageH]
  · rw [i.mapH_preimageH, C.hid_right]

def induced (hd : IsCoveringDense i τ) : GrothendieckTopology i.D where
  IsCovering := InducedCovering i τ
  covering_max d := by
    apply liftCover hd _ _ (τ.covering_max _)
    intro e f _
    exact ⟨e, C.hid _, i.preimageH f, trivial, by rw [i.mapH_preimageH, C.hid_right]⟩
  covering_pullback := by
    intro d e f R hr
    apply liftCover hd _ _ (τ.covering_pullback (i.mapH f) _ hr)
    rintro a g ⟨b,k,r,hr',eq⟩
    refine ⟨a, C.hid _, i.preimageH g, ?_, by rw [i.mapH_preimageH, C.hid_right]⟩
    change R.mem (i.D.hcomp f (i.preimageH g))
    have he : i.D.hcomp f (i.preimageH g) = i.D.hcomp r (i.preimageH k) := by
      apply Function.LeftInverse.injective (fun t => i.preimageH_mapH t)
      rw [i.mapH_comp, i.mapH_comp, i.mapH_preimageH, i.mapH_preimageH]
      exact eq
    rw [he]
    exact R.closed _ hr'
  covering_trans := by
    intro d R T hr h
    apply τ.covering_trans (generatedSieve i R) _ hr
    rintro x _ ⟨e,g,r,hr',rfl⟩
    apply liftCover hd _ _ (τ.covering_pullback g _ (h e r hr'))
    rintro a f ⟨b,k,t,ht,eq⟩
    refine ⟨b,k,i.D.hcomp r t,ht,?_⟩
    rw [i.mapH_comp, ← C.hassoc, ← C.hassoc, eq]

variable {PC : PShCat S C} {PD : PShCat S i.D} {K : KanTriple i PC PD}

lemma descent (hk : IsLocallyKanDense K τ) : IsHypercompleteDescent K τ := by
  intro X Y a ha F hf
  have he := K.epsBang_local_of_yoneda τ hk
  have hb := S.equiv_comp (K.adjBang_equiv (K.iStar Y) F) (ha (K.iStar F)).1
  rw [K.adjBang_nat_left] at hb
  have hc := S.equiv_comp (he Y F hf) (S.equiv_of_comp_left hb (K.adjBang_equiv _ _))
  rw [← PC.precomp_comp, ← K.epsBang_nat, PC.precomp_comp] at hc
  exact S.equiv_of_comp_left hc (he X F hf)

lemma comparison {τD : GrothendieckTopology i.D}
    (hi : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hd : IsCoveringDense i τ) (hk : IsLocallyKanDense K τ) :
    SheafEquivalence K τ τD := by
  have unit : ∀ F, IsSheaf PC τ F → PShEquiv PC (K.etaLower F) := by
    intro F hf
    apply PC.yoneda_detects_equiv
    intro c
    have h := S.equiv_comp (hk c F hf) (K.adjBang_equiv _ F)
    rw [K.mate_identity] at h
    exact S.equiv_of_comp_left h (K.adjLower_equiv _ _)
  constructor
  · intro F hf d R hr
    have h := S.equiv_comp (hf _ _ ((hi d R).mp hr))
      (descent hk _ (K.sieveFactor_iStar_equiv R) F hf)
    rw [← PC.precomp_comp, K.sieveFactor_comm, PC.precomp_comp] at h
    have hb := S.equiv_of_comp_right h ((K.yonedaComp_equiv d F).1)
    have hc := S.equiv_comp hb (K.adjBang_equiv _ F)
    rw [← K.adjBang_nat_left] at hc
    exact S.equiv_of_comp_right hc (K.adjBang_equiv _ _)
  · intro G hg c R hr
    have h := K.sieve_pullback_descent c R G (fun d f =>
      hg d _ ((hi d _).mpr (restrictCover hd _ (τ.covering_pullback f R hr))))
    have hc := S.equiv_comp (K.adjLower_equiv _ G) h
    rw [K.adjLower_nat_left] at hc
    exact S.equiv_of_comp_left hc (K.adjLower_equiv _ _)
  · exact unit
  · exact fun G _ => K.epsLower_equiv G
  · intro X Y _ hy
    rw [← K.iStarMapSpace_eq]
    exact S.equiv_comp (unit Y hy X).2 (K.adjLower_equiv _ _)
  · intro X Y _ _
    apply S.equiv_of_comp_left _ (K.adjLower_equiv (K.iLower X) Y)
    rw [K.iLowerMapSpace_eq]
    exact (K.epsLower_equiv X Y).1

def spaces : SpaceCat where
  Space := PUnit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  IsEquiv := fun _ => True
  equiv_id := by intros; trivial
  equiv_comp := by intros; trivial
  equiv_of_comp_right := by intros; trivial
  equiv_of_comp_left := by intros; trivial

def cat (A : Type) : InftyCat spaces where
  Obj := A
  hHom := fun _ _ => Unit
  hid := fun _ => ()
  hcomp := fun _ _ => ()
  hid_left := by intros; rfl
  hid_right := by intros; rfl
  hassoc := by intros; rfl
  Map := fun _ _ => PUnit.unit

def inc : FullSubCat (cat Bool) where
  D := cat Unit
  obj := fun _ => false
  mapH := fun _ => ()
  mapH_id := by intros; rfl
  mapH_comp := by intros; rfl
  preimageH := fun _ => ()
  mapH_preimageH := by intros; rfl
  preimageH_mapH := by intros; rfl
  mapSpace := fun _ _ => ()
  mapSpace_equiv := by intros; exact True.intro

def topol : GrothendieckTopology (cat Bool) where
  IsCovering := fun _ _ => True
  covering_max := by intros; trivial
  covering_pullback := by intros; trivial
  covering_trans := by intros; trivial

def presh (B : InftyCat spaces) : PShCat spaces B where
  Obj := PUnit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  Map := fun _ _ => PUnit.unit
  precomp := fun _ _ => ()
  postcomp := fun _ _ => ()
  precomp_id := by intros; rfl
  precomp_comp := by intros; rfl
  postcomp_id := by intros; rfl
  postcomp_comp := by intros; rfl
  yoneda := fun _ => PUnit.unit
  sieveObj := fun _ => PUnit.unit
  sieveIncl := fun _ => ()
  yoneda_detects_equiv := by intros; exact ⟨True.intro, True.intro⟩

def triple : KanTriple inc (presh (cat Bool)) (presh inc.D) where
  iBang := fun _ => PUnit.unit
  iStar := fun _ => PUnit.unit
  iLower := fun _ => PUnit.unit
  iBangMap := fun _ => ()
  iStarMap := fun _ => ()
  iLowerMap := fun _ => ()
  iStarMapSpace := fun _ _ => ()
  iLowerMapSpace := fun _ _ => ()
  adjBang := fun _ _ => ()
  adjBang_equiv := by intros; exact True.intro
  adjBang_nat_left := by intros; rfl
  etaBang := fun _ => ()
  epsBang := fun _ => ()
  epsBang_nat := by intros; rfl
  triangle_bang := by intros; rfl
  adjLower := fun _ _ => ()
  adjLower_equiv := by intros; exact True.intro
  adjLower_nat_left := by intros; rfl
  etaLower := fun _ => ()
  epsLower := fun _ => ()
  etaBang_equiv := fun _ _ => ⟨True.intro, True.intro⟩
  epsLower_equiv := fun _ _ => ⟨True.intro, True.intro⟩
  iStarMapSpace_eq := by intros; rfl
  iLowerMapSpace_eq := by intros; rfl
  mate_identity := by intros; rfl
  sieve_pullback_descent := by intros; exact True.intro
  yonedaComp := fun _ => ()
  yonedaComp_equiv := fun _ _ => ⟨True.intro, True.intro⟩
  sieveFactor := fun _ => ()
  sieveFactor_comm := by intros; rfl
  sieveFactor_iStar_equiv := fun _ _ => ⟨True.intro, True.intro⟩
  epsBang_local_of_yoneda := fun _ _ _ _ _ => True.intro

end OMA.Aux_mo_263737

open OMA.S_mo_263737 OMA.Aux_mo_263737

theorem OMA.solution : type_of% @OMA.S_mo_263737.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S C i τ hd
    exact ⟨induced hd, fun _ _ => Iff.rfl⟩
  · intro S C i τ PC PD K τD hi hd hk
    exact comparison hi hd hk
  · intro S C i τ PC PD K τD h c F hf
    have he := S.equiv_comp (h.unit_equiv F hf (PC.yoneda c)).2
      (K.adjLower_equiv _ (K.iStar F))
    rw [← K.mate_identity] at he
    exact S.equiv_of_comp_left he (K.adjBang_equiv _ _)
  · intro S C i τ PC PD K τD hi hd hh
    have hk : IsLocallyKanDense K τ := by
      intro c
      apply hh
      intro Z
      let X := PC.yoneda c
      have he := K.etaBang_equiv (K.iStar X) Z
      constructor
      · apply S.equiv_of_comp_left _ he.1
        rw [← PD.precomp_comp, K.triangle_bang, PD.precomp_id]
        exact S.equiv_id _
      · apply S.equiv_of_comp_right _ he.2
        rw [← PD.postcomp_comp, K.triangle_bang, PD.postcomp_id]
        exact S.equiv_id _
    exact ⟨hk, comparison hi hd hk⟩
  · exact ⟨spaces, cat Bool, inc, topol, _, _, triple,
      ⟨true, fun _ => Bool.false_ne_true⟩, fun _ => True.intro, fun _ _ _ => True.intro⟩
