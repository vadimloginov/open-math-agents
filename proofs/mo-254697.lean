import OMAStatements.S_mo_254697
import Mathlib

-- Problem: mo-254697
-- Upstream: https://mathoverflow.net/questions/254697
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_254697
open CategoryTheory OMA.S_mo_254697 Localization.Construction

def bad (X : Dg) := ∃ x, X.Boundary 0 (X.ident x)

lemma back {X Y : Dg} (F : X ⟶ Y) (h : quasiEquiv F) : bad Y → bad X := by
  rintro ⟨y, s, hs, ds⟩
  obtain ⟨x, f, g, hf, hg, ⟨t, ht, dt⟩, _⟩ := h.2.2 y
  refine ⟨x, h.1 x x 0 _ ⟨X.id_degree x, X.id_closed x⟩ ?_⟩
  rw [F.map_id]
  have p := Y.comp_degree _ _ _ 0 (0-1) f s hf.1 hs
  rw [zero_add] at p
  have q := Y.comp_degree _ _ _ (0-1) 0 _ g p hg.1
  rw [add_zero] at q
  refine ⟨Y.comp _ _ _ (Y.comp _ _ _ f s) g - t, by rw [map_sub, q, ht], ?_⟩
  rw [map_sub, dt, Y.leibniz _ _ _ 0 _ g hg.1, Y.leibniz _ _ _ (0-1) f s hs,
    hf.2, hg.2, ds, Y.comp_id]
  simp

def start (X Y : Dg) (h : IsEmpty X.Obj) : X ⟶ Y where
  obj x := (h.false x).elim
  hom x := (h.false x).elim
  map_id x := (h.false x).elim
  map_comp x := (h.false x).elim
  map_d x := (h.false x).elim
  map_proj x := (h.false x).elim

lemma uniq {X Y : Dg} (h : IsEmpty X.Obj) (f g : X ⟶ Y) : f = g := by
  change DgMap X Y at f g
  obtain ⟨a, b, _, _, _, _⟩ := f
  obtain ⟨c, d, _, _, _, _⟩ := g
  have e : a = c := funext fun x => (h.false x).elim
  subst c
  exact DgMap.ext rfl (heq_of_eq (funext fun x => (h.false x).elim))

abbrev orig (X : Hqe) := (objEquiv quasiEquiv).symm X

def good : MorphismProperty Hqe := fun X Y f =>
  (Nonempty (orig X).Obj → Nonempty (orig Y).Obj) ∧
  (bad (orig X) → bad (orig Y)) ∧
  ∀ (T : Dg) (h : IsEmpty T.Obj),
    Q.map (start T (orig X) h) ≫ f = Q.map (start T (orig Y) h)

lemma allGood {X Y : Hqe} (f : X ⟶ Y) : good f := by
  let : good.IsStableUnderComposition := by
    constructor
    intro X Y Z a b ha hb
    refine ⟨hb.1 ∘ ha.1, hb.2.1 ∘ ha.2.1, fun T h => ?_⟩
    erw [← Category.assoc, ha.2.2 T h, hb.2.2 T h]
  suffices good = ⊤ by rw [this]; trivial
  apply morphismProperty_eq_top
  · intro U V F
    refine ⟨Nonempty.map F.obj, ?_, fun T h => ?_⟩
    · change bad U → bad V
      rintro ⟨x, s, p, d⟩
      exact ⟨F.obj x, F.hom x x s, by rw [← F.map_proj, p], by rw [← F.map_d, d, F.map_id]⟩
    · erw [← Q.map_comp, uniq h (start T U h ≫ F) (start T V h)]
      rfl
  · intro U V F hf
    refine ⟨?_, back F hf, fun T h => ?_⟩
    · rintro ⟨y⟩
      exact ⟨(hf.2.2 y).choose⟩
    · apply (cancel_mono (wIso F hf).hom).mp
      change (Q.map (start T V h) ≫ (wIso F hf).inv) ≫ (wIso F hf).hom =
        Q.map (start T U h) ≫ Q.map F
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Q.map_comp,
        uniq h (start T U h ≫ F) (start T V h)]

lemma uniqueFrom {T Y : Dg} (h : IsEmpty T.Obj) (f : Q.obj T ⟶ Q.obj Y) :
    f = Q.map (start T Y h) := by
  have e := (allGood f).2.2 T h
  change Q.map (start T T h) ≫ f = Q.map (start T Y h) at e
  rwa [uniq h (start T T h) (𝟙 T), Q.map_id, Category.id_comp] at e

lemma zeroBad {T : Type} (x : T) : bad (zeroHoms T) :=
  ⟨x, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

lemma rep (B : Dg) (hb : ¬bad B) : IsRHom (Q.obj B) (Q.obj emptyDg) := by
  have single (X : Hqe) : Subsingleton (X ⟶ Q.obj emptyDg) := by
    constructor
    intro f g
    have h : IsEmpty (orig X).Obj := ⟨fun x => Empty.elim ((allGood f).1 ⟨x⟩).some⟩
    exact (uniqueFrom h f).trans (uniqueFrom h g).symm
  have emp (X : Hqe) (f : tensorA.obj X ⟶ Q.obj B) : IsEmpty (orig X).Obj :=
    ⟨fun x => hb ((allGood f).2.1 (zeroBad (T := (orig X).Obj) x))⟩
  refine ⟨fun X => {
    toFun := fun f => Q.map (start (orig X) emptyDg (emp X f))
    invFun := fun f => Q.map (start (zeroHoms (orig X).Obj) B
      ⟨fun x => Empty.elim ((allGood f).1 ⟨x⟩).some⟩)
    left_inv := fun f => (uniqueFrom (T := zeroHoms (orig X).Obj) (Y := B) (emp X f) f).symm
    right_inv := fun _ => (single X).elim _ _ }, fun X _ _ _ => (single X).elim _ _⟩

def ringDg : Dg where
  Obj := Unit
  Hom _ _ := ModuleCat.of ℤ ℤ
  proj _ _ n := if n = 0 then LinearMap.id else 0
  d _ _ := 0
  ident _ := (1 : ℤ)
  comp _ _ _ := LinearMap.mul ℤ ℤ
  project := by
    intro X Y n m f
    by_cases hm : m = 0
    · subst m
      by_cases hn : n = 0 <;> simp [hn]
    · simp [hm]
  decompose := by intros; exact ⟨{0}, by simp⟩
  d_sq := by intros; rfl
  d_degree := by intros; simp
  id_degree := by intros; simp
  id_closed := by intros; rfl
  id_comp := fun _ _ f => one_mul (f : ℤ)
  comp_id := fun _ _ f => mul_one (f : ℤ)
  assoc := fun _ _ _ _ f g h => mul_assoc (f : ℤ) g h
  comp_degree := by
    intro X Y Z n m f g hf hg
    by_cases hn : n = 0
    · subst n
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm] at hg
        rw [← hg]
        simp
    · simp [hn] at hf
      rw [← hf]
      simp
  leibniz := by intros; simp

lemma ringGood : ¬bad ringDg := by
  rintro ⟨_, _, _, e⟩
  exact zero_ne_one (α := ℤ) e

lemma distinct (T : Dg) (x : T.Obj) : ¬Nonempty (Q.obj T ≅ Q.obj emptyDg) := by
  rintro ⟨e⟩
  exact Empty.elim ((allGood e.hom).1 ⟨x⟩).some

end OMA.Aux_mo_254697

open CategoryTheory OMA.S_mo_254697 OMA.Aux_mo_254697

theorem OMA.solution : type_of% @OMA.S_mo_254697.main := by
  exact ⟨distinct A (), Q.obj ringDg, Q.obj emptyDg, Q.obj emptyDg, Q.obj emptyDg,
    rep ringDg ringGood, rep emptyDg (fun ⟨x, _⟩ => Empty.elim x),
    ⟨Iso.refl _⟩, distinct ringDg ()⟩
