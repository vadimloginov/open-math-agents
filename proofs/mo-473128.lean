import OMAStatements.S_mo_473128
import Mathlib

-- Problem: mo-473128
-- Upstream: https://mathoverflow.net/questions/473128
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


open CategoryTheory.Limits OMA.S_mo_473128
namespace OMA.Aux_mo_473128

variable {C : Type*} [Category* C]

theorem fork {J : Type*} [Category* J] {G : J ⥤ C} (t : Cone G)
    {A B D : J} (c : A ⟶ D) (d : B ⟶ D)
    (cover : ∀ j : J, Nonempty (A ⟶ j) ∨ B = j)
    (uniqueA : ∀ {j : J} (u v : A ⟶ j), u = v)
    (uniqueB : ∀ u : B ⟶ B, u = 𝟙 B)
    (overlap : ∀ {j : J} (_ : A ⟶ j) (v : B ⟶ j), ∃ w : D ⟶ j, d ≫ w = v) :
    Nonempty (IsLimit t) ↔ IsPullback (t.π.app A) (t.π.app B) (G.map c) (G.map d) := by
  have eq := (t.w c).trans (t.w d).symm
  have extLeg (u v : Cone G) (m : u.pt ⟶ v.pt)
      (a : m ≫ v.π.app A = u.π.app A) (b : m ≫ v.π.app B = u.π.app B) :
      ∀ j, m ≫ v.π.app j = u.π.app j := by
    intro j
    rcases cover j with ⟨⟨f⟩⟩ | rfl
    · rw [← v.w f, ← Category.assoc, a, u.w]
    · exact b
  constructor
  · rintro ⟨h⟩
    have build (s : PullbackCone (G.map c) (G.map d)) :
        ∃ m : s.pt ⟶ t.pt, m ≫ t.π.app A = s.fst ∧ m ≫ t.π.app B = s.snd := by
      have legs (j : J) : ∃ l : s.pt ⟶ G.obj j,
          (∀ u : A ⟶ j, s.fst ≫ G.map u = l) ∧
          (∀ v : B ⟶ j, s.snd ≫ G.map v = l) := by
        rcases cover j with ⟨⟨u⟩⟩ | rfl
        · refine ⟨s.fst ≫ G.map u, fun a => by rw [uniqueA a u], fun v => ?_⟩
          obtain ⟨w, rfl⟩ := overlap u v
          rw [uniqueA u (c ≫ w), G.map_comp, G.map_comp, ← Category.assoc,
            ← s.condition, Category.assoc]
        · refine ⟨s.snd, fun a => ?_, fun v => by rw [uniqueB v, G.map_id, Category.comp_id]⟩
          obtain ⟨w, hw⟩ := overlap a (𝟙 B)
          rw [uniqueA a (c ≫ w), G.map_comp, ← Category.assoc, s.condition,
            Category.assoc, ← G.map_comp, hw, G.map_id, Category.comp_id]
      choose l hl using legs
      let q : Cone G := { pt := s.pt, π := {
        app := l
        naturality := by
          intro i j f
          change 𝟙 s.pt ≫ l j = l i ≫ G.map f
          rw [Category.id_comp]
          rcases cover i with ⟨⟨u⟩⟩ | rfl
          · rw [← (hl i).1 u, Category.assoc, ← G.map_comp, (hl j).1]
          · rw [← (hl B).2 (𝟙 B), G.map_id, Category.comp_id, (hl j).2] } }
      refine ⟨h.lift q, ?_, ?_⟩
      · rw [h.fac]; exact ((hl A).1 (𝟙 A)).symm.trans (by simp)
      · rw [h.fac]; exact ((hl B).2 (𝟙 B)).symm.trans (by simp)
    choose m hm using build
    refine ⟨⟨eq⟩, ⟨PullbackCone.IsLimit.mk eq m (fun s => (hm s).1)
      (fun s => (hm s).2) ?_⟩⟩
    intro s n hn kn
    apply h.hom_ext
    intro j
    rcases cover j with ⟨⟨u⟩⟩ | rfl
    · rw [← t.w u, ← Category.assoc, ← Category.assoc, hn, (hm s).1]
    · exact kn.trans (hm s).2.symm
  · intro h
    have w (s : Cone G) := (s.w c).trans (s.w d).symm
    refine ⟨IsLimit.mk (fun s => h.lift _ _ (w s)) (fun s =>
      extLeg s t _ (h.lift_fst _ _ _) (h.lift_snd _ _ _)) ?_⟩
    intro s m hm
    exact h.hom_ext ((hm A).trans (h.lift_fst _ _ _).symm)
      ((hm B).trans (h.lift_snd _ _ _).symm)

abbrev S := AugmentedSimplexCategoryᵒᵖ
abbrev P := Fin 2 × S
abbrev T : S := Opposite.op WithInitial.star
def term : IsTerminal T := IsInitial.op _ WithInitial.starInitial
abbrev H (x : S) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x) := (arrow01, 𝟙 x)
abbrev V (i : Fin 2) {x y : S} (f : x ⟶ y) : (i,x) ⟶ (i,y) := (𝟙 i, f)

lemma pe {p q : P} {f g : p ⟶ q} (e : f.2 = g.2) : f = g :=
  Prod.ext (Subsingleton.elim _ _) e

lemma square {x y : S} (f : x ⟶ y) : H x ≫ V 1 f = V 0 f ≫ H y := by
  apply pe
  exact (Category.id_comp f).trans (Category.comp_id f).symm

variable (F : P ⥤ C)
abbrev E := Functor.RightExtension.mk F (𝟙 (subDiag.ι ⋙ F))

lemma atZero (x : S) :
    Nonempty (IsLimit ((E F).coneAt (0,x))) ↔
    IsPullback (F.map (H x)) (F.map (V 0 (term.from x)))
      (F.map (V 1 (term.from x))) (F.map (H T)) := by
  let J := StructuredArrow ((0 : Fin 2), x) subDiag.ι
  let A : J := StructuredArrow.mk (T := subDiag.ι) (Y := (⟨(1,x), Or.inr rfl⟩ : subDiag.FullSubcategory)) (H x)
  let B : J := StructuredArrow.mk (T := subDiag.ι) (Y := (⟨(0,T), Or.inl ⟨rfl,rfl⟩⟩ : subDiag.FullSubcategory)) (V 0 (term.from x))
  let D : J := StructuredArrow.mk (T := subDiag.ι) (Y := (⟨(1,T), Or.inr rfl⟩ : subDiag.FullSubcategory)) (V 0 (term.from x) ≫ H T)
  let c : A ⟶ D := StructuredArrow.homMk (ObjectProperty.homMk (V 1 (term.from x)))
    (square _)
  let d : B ⟶ D := StructuredArrow.homMk (ObjectProperty.homMk (H T)) rfl
  have cover (j : J) : Nonempty (A ⟶ j) ∨ B = j := by
    obtain ⟨⟨⟨i,y⟩,hp⟩,g,rfl⟩ := StructuredArrow.mk_surjective j
    change (i = 0 ∧ y = T) ∨ i = 1 at hp
    rcases hp with ⟨rfl,rfl⟩ | rfl
    · right
      have e : g = V 0 (term.from x) := pe (term.hom_ext _ _)
      subst g
      rfl
    · left
      exact ⟨StructuredArrow.homMk (ObjectProperty.homMk (V 1 g.2))
        (pe (Category.id_comp g.2))⟩
  have ua {j : J} (u v : A ⟶ j) : u = v := by
    apply StructuredArrow.hom_ext
    apply subDiag.ι.map_injective
    apply pe
    have e := congrArg (fun f => f.2) ((StructuredArrow.w u).trans (StructuredArrow.w v).symm)
    change 𝟙 x ≫ (subDiag.ι.map u.right).2 = 𝟙 x ≫ (subDiag.ι.map v.right).2 at e
    simpa only [Category.id_comp] using e
  have ub (u : B ⟶ B) : u = 𝟙 B := by
    apply StructuredArrow.hom_ext
    apply subDiag.ι.map_injective
    exact pe (term.hom_ext _ _)
  have ov {j : J} (u : A ⟶ j) (v : B ⟶ j) : ∃ w : D ⟶ j, d ≫ w = v := by
    let k : D.right.obj ⟶ j.right.obj := ((subDiag.ι.map u.right).1, (subDiag.ι.map v.right).2)
    have e : H T ≫ k = subDiag.ι.map v.right := pe (Category.id_comp _)
    refine ⟨StructuredArrow.homMk (ObjectProperty.homMk k) ?_, ?_⟩
    · change (V 0 (term.from x) ≫ H T) ≫ k = j.hom
      rw [Category.assoc, e]
      exact StructuredArrow.w v
    · apply StructuredArrow.hom_ext
      apply subDiag.ι.map_injective
      exact e
  refine (fork ((E F).coneAt (0,x)) c d cover ua ub ov).trans ?_
  change IsPullback (F.map (H x) ≫ 𝟙 _) (F.map (V 0 (term.from x)) ≫ 𝟙 _)
    (F.map (V 1 (term.from x))) (F.map (H T)) ↔ _
  rw [Category.comp_id, Category.comp_id]

lemma atOne (x : S) : Nonempty (IsLimit ((E F).coneAt (1,x))) := by
  let j : subDiag.FullSubcategory := ⟨(1,x), Or.inr rfl⟩
  let a : StructuredArrow ((1 : Fin 2),x) subDiag.ι :=
    StructuredArrow.mk (T := subDiag.ι) (Y := j) (𝟙 _)
  let t := (E F).coneAt (1,x)
  have e : t.π.app a = 𝟙 (F.obj (1,x)) := by
    change F.map (𝟙 _) ≫ 𝟙 _ = _
    rw [F.map_id, Category.comp_id]
  refine ⟨IsLimit.mk (fun s => s.π.app a) ?_ ?_⟩
  · intro s b
    let u : a ⟶ b := StructuredArrow.homMk (ObjectProperty.homMk b.hom)
      (Category.id_comp _)
    change s.π.app a ≫ t.π.app b = _
    rw [← t.w u, e]
    erw [Category.id_comp]
    exact s.w u
  · intro s m hm
    have h : m ≫ t.π.app a = _ := hm a
    rw [e] at h
    exact (Category.comp_id m).symm.trans h

lemma vc (i : Fin 2) {x y : S} (f : x ⟶ y) :
    F.map (V i f) ≫ F.map (V i (term.from y)) = F.map (V i (term.from x)) := by
  rw [← F.map_comp]
  exact congrArg F.map (pe (term.hom_ext _ _))

end OMA.Aux_mo_473128

open OMA.Aux_mo_473128

theorem OMA.solution : type_of% @OMA.S_mo_473128.main := by
  intro C inst F
  constructor
  · rintro ⟨h⟩ x y f
    apply IsPullback.of_bot _ _ ((atZero F y).mp ⟨h (0,y)⟩)
    · rw [vc, vc]
      exact (atZero F x).mp ⟨h (0,x)⟩
    · rw [← F.map_comp, ← F.map_comp, square]
  · intro h
    suffices ∀ p : P, Nonempty (IsLimit ((E F).coneAt p)) from
      ⟨fun p => Classical.choice (this p)⟩
    rintro ⟨i,x⟩
    fin_cases i
    · exact (atZero F x).mpr (h (term.from x))
    · exact atOne F x
