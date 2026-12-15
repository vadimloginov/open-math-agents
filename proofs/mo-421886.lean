import OMAStatements.S_mo_421886
import Mathlib

-- Problem: mo-421886
-- Upstream: https://mathoverflow.net/questions/421886
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_421886
open OMA.S_mo_421886

variable {C : Cat} {L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
  (H : IsOrthFactSys C L R)
include H

lemma rigid {A B D : C.Obj} {l : C.Hom A B} {r : C.Hom B D}
    (hl : L l) (hr : R r) (d : C.Hom B B)
    (a : C.comp d l = l) (b : C.comp r d = r) : d = C.id B := by
  obtain ⟨_, _, u⟩ := H.lift l r l r hl hr rfl
  exact (u d a b).trans (u _ (C.id_comp l) (C.comp_id r)).symm

lemma left {A B : C.Obj} (f : C.Hom A B)
    (p : ∀ {X Y} (r : C.Hom X Y) (u : C.Hom A X) (v : C.Hom B Y),
      R r → C.comp r u = C.comp v f →
      ∃ d, C.comp d f = u ∧ C.comp r d = v) : L f := by
  obtain ⟨M,l,r,a,b,e⟩ := H.factor f
  obtain ⟨d,h,k⟩ := p r l (C.id B) b (by rw [e,C.id_comp])
  have t := rigid H a b (C.comp d r) (by rw [C.assoc,e,h])
    (by rw [← C.assoc,k,C.id_comp])
  exact e ▸ H.L_comp_iso r l ⟨d,t,k⟩ a

lemma right {A B : C.Obj} (f : C.Hom A B)
    (p : ∀ {X Y} (l : C.Hom X Y) (u : C.Hom X A) (v : C.Hom Y B),
      L l → C.comp f u = C.comp v l →
      ∃ d, C.comp d l = u ∧ C.comp f d = v) : R f := by
  obtain ⟨M,l,r,a,b,e⟩ := H.factor f
  obtain ⟨d,h,k⟩ := p l (C.id A) r a (by rw [e,C.comp_id])
  have t := rigid H a b (C.comp l d) (by rw [C.assoc,h,C.comp_id])
    (by rw [← C.assoc,e,k])
  exact e ▸ H.R_iso_comp r l b ⟨d,h,t⟩

omit H
lemma extAb {A B} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma extC {A B} {f g : CochMap A B} (h : ∀ k, f.fn k = g.fn k) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma diag {A B X Y} (l : AbHom A B) (r : AbHom X Y)
    (u : AbHom A X) (v : AbHom B Y)
    (p : IsAbIso l ∨ IsAbIso r)
    (e : ∀ x, r.toFun (u.toFun x) = v.toFun (l.toFun x)) :
    ∃ d : AbHom B X, (∀ x, d.toFun (l.toFun x) = u.toFun x) ∧
      ∀ y, r.toFun (d.toFun y) = v.toFun y := by
  rcases p with ⟨g,a,b⟩ | ⟨g,a,b⟩
  · exact ⟨u.comp g, fun x => congrArg u.toFun (a x),
      fun y => (e _).trans (congrArg v.toFun (b y))⟩
  · exact ⟨g.comp v, fun x => (congrArg g.toFun (e x).symm).trans (a _), fun y => b _⟩

lemma uniq {A B X Y} (l : AbHom A B) (r : AbHom X Y)
    (p : IsAbIso l ∨ IsAbIso r) (f g : B.Carrier → X.Carrier)
    (a : ∀ x, f (l.toFun x) = g (l.toFun x))
    (b : ∀ y, r.toFun (f y) = r.toFun (g y)) (y) : f y = g y := by
  rcases p with ⟨i,_,h⟩ | ⟨i,h,_⟩
  · simpa only [h] using a (i.toFun y)
  · simpa only [h] using congrArg i.toFun (b y)

lemma abcomp {A B D} {f : AbHom A B} {g : AbHom B D}
    (a : IsAbIso f) (b : IsAbIso g) : IsAbIso (g.comp f) := by
  obtain ⟨i,h,k⟩ := a
  obtain ⟨j,s,t⟩ := b
  exact ⟨i.comp j, fun x => (congrArg i.toFun (s _)).trans (h x),
    fun y => (congrArg g.toFun (k _)).trans (t y)⟩

lemma component {A B : CochZ} {f : CochMap A B} (h : IsIso CochCat f) (k) :
    IsAbIso (f.fn k) := by
  obtain ⟨g,a,b⟩ := h
  change CochMap B A at g
  exact ⟨g.fn k, fun x => congrArg (fun z : CochMap A A => (z.fn k).toFun x) a,
    fun y => congrArg (fun z : CochMap B B => (z.fn k).toFun y) b⟩

lemma system (n : Int) : IsOrthFactSys CochCat (CochL n) (CochR n) := by
  constructor
  · intro A B f
    change CochZ at A B
    change CochMap A B at f
    have fac (k : Int) : ∃ (M : AbGrp) (l : AbHom (A.obj k) M) (r : AbHom M (B.obj k)),
        (k ≤ n → IsAbIso l) ∧ (k > n → IsAbIso r) ∧
        ∀ x, r.toFun (l.toFun x) = (f.fn k).toFun x := by
      have i (G) : IsAbIso (AbHom.id G) := ⟨AbHom.id G, fun _ => rfl, fun _ => rfl⟩
      by_cases h : k ≤ n
      · exact ⟨_, AbHom.id _, f.fn k, fun _ => i _, by omega, fun _ => rfl⟩
      · exact ⟨_, f.fn k, AbHom.id _, by omega, fun _ => i _, fun _ => rfl⟩
    choose M l r hl hr eq using fac
    have p (k j : Int) (h : k ≤ j) : IsAbIso (l k) ∨ IsAbIso (r j) := by
      by_cases a : k ≤ n
      · exact .inl (hl k a)
      · exact .inr (hr j (by omega))
    have step (k : Int) := diag (l k) (r (k+1)) ((l (k+1)).comp (A.d k))
      ((B.d k).comp (r k)) (p _ _ (by omega)) (by
        intro x
        simp only [AbHom.comp, eq, f.comm])
    choose d dl dr using step
    simp only [AbHom.comp] at dl dr
    have sq (k : Int) (x : (M k).Carrier) :
        (d (k+1)).toFun ((d k).toFun x) = (M (k+1+1)).zero := by
      exact uniq (l k) (r (k+1+1)) (p _ _ (by omega))
        (fun y => (d (k+1)).toFun ((d k).toFun y)) (fun _ => (M (k+1+1)).zero)
        (by intro y; simp only [dl,A.d_sq,AbHom.map_zero])
        (by intro y; simp only [dr,B.d_sq,AbHom.map_zero]) x
    refine ⟨⟨M,d,sq⟩, ⟨l,fun k x => (dl k x).symm⟩, ⟨r,dr⟩, hl, hr, ?_⟩
    exact extC fun k => extAb (eq k)
  · intro A B X Y l r u v hl hr e
    change CochZ at A B X Y
    change CochMap A B at l
    change CochMap X Y at r
    change CochMap A X at u
    change CochMap B Y at v
    have p (k j : Int) (h : k ≤ j) : IsAbIso (l.fn k) ∨ IsAbIso (r.fn j) := by
      by_cases a : k ≤ n
      · exact .inl (hl k a)
      · exact .inr (hr j (by omega))
    have step (k) := diag (l.fn k) (r.fn k) (u.fn k) (v.fn k) (p k k le_rfl)
      (fun x => congrArg (fun z : CochMap A Y => (z.fn k).toFun x) e)
    choose d dl dr using step
    have comm (k : Int) (x : (B.obj k).Carrier) :
        (d (k+1)).toFun ((B.d k).toFun x) = (X.d k).toFun ((d k).toFun x) := by
      exact uniq (l.fn k) (r.fn (k+1)) (p _ _ (by omega))
        (fun y => (d (k+1)).toFun ((B.d k).toFun y))
        (fun y => (X.d k).toFun ((d k).toFun y))
        (by intro y; rw [← l.comm,dl,dl,u.comm])
        (by intro y; rw [dr,r.comm,dr,v.comm]) x
    refine ⟨⟨d,comm⟩, ⟨extC fun k => extAb (dl k), extC fun k => extAb (dr k)⟩, ?_⟩
    intro g a b
    change CochMap B X at g
    exact extC fun k => extAb (uniq (l.fn k) (r.fn k) (p k k le_rfl)
      (g.fn k).toFun (d k).toFun
      (fun x => (congrArg (fun z : CochMap A X => (z.fn k).toFun x) a).trans (dl k x).symm)
      (fun x => (congrArg (fun z : CochMap B Y => (z.fn k).toFun x) b).trans (dr k x).symm))
  · intro A B D e l he hl k h
    exact abcomp (hl k h) (component he k)
  · intro A B D r e hr he k h
    exact abcomp (component he k) (hr k h)


lemma collapse (n : Int) (X : CochZ) (h : IsCatTruncated n X) : IsZeroCoch X := by
  let k := n + 1
  let A := shiftCoch (-k) X
  have aux (a b c m : Int) (p : a+1 = b) (q : b = c) (s : c = m+1) (t : a = m)
      (x : (X.obj a).Carrier) :
      (abCast (congrArg X.obj s)).toFun ((abCast (congrArg X.obj q)).toFun
        ((abCast (congrArg X.obj p)).toFun ((X.d a).toFun x))) =
      (X.d m).toFun ((abCast (congrArg X.obj t)).toFun x) := by
    subst m b c
    rfl
  have e (m : Int) : m+k+ -k = m := by omega
  let f : CochMap (shiftCoch k A) X :=
    ⟨fun m => abCast (congrArg X.obj (e m)), fun m x =>
      aux (m+k+ -k) ((m+k+1)+ -k) ((m+1+k)+ -k) m (by omega) (by omega)
        (e (m+1)) (e m) x⟩
  have z := h A k (by unfold k; omega) f
  intro m x
  have all (y : (X.obj (m+k+ -k)).Carrier) :
      (abCast (congrArg X.obj (e m))).toFun y = (X.obj m).zero :=
    congrArg (fun g : CochMap (shiftCoch k A) X => (g.fn m).toFun y) z
  have back (G H : AbGrp) (p : G = H) (y : H.Carrier) :
      (abCast p).toFun ((abCast p.symm).toFun y) = y := by subst H; rfl
  exact (back _ _ (congrArg X.obj (e m)) x).symm.trans (all _)

lemma trunc (n : Int) (K : CochZ) : CochR n (cochTerminal.toTerm K) ↔
    ∀ k : Int, k > n → ∀ x : (K.obj k).Carrier, x = (K.obj k).zero := by
  constructor
  · intro h k hk x
    obtain ⟨g,a,_⟩ := h k hk
    exact (a x).symm.trans g.map_zero
  · intro h k hk
    exact ⟨AbHom.zero _ _, fun x => (h k hk x).symm, fun _ => rfl⟩

lemma sets : IsOrthFactSys SetCat IsSurj IsInj := by
  constructor
  · intro A B f
    change Type at A B
    change A → B at f
    refine ⟨↥(Set.range f), fun a => ⟨f a,a,rfl⟩, Subtype.val, ?_, ?_, rfl⟩
    · rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    · exact fun _ _ h => Subtype.ext h
  · intro A B X Y l r u v hl hr e
    change Type at A B X Y
    change A → B at l
    change X → Y at r
    change A → X at u
    change B → Y at v
    choose i hi using hl
    have a (x) : r (u x) = v (l x) := congrFun e x
    have b (y) : r (u (i y)) = v y := (a _).trans (congrArg v (hi y))
    refine ⟨fun y => u (i y), ⟨funext (fun x => hr _ _ ((b _).trans (a x).symm)),
      funext b⟩, ?_⟩
    intro g _ t
    exact funext fun y => hr _ _ ((congrFun t y).trans (b y).symm)
  · rintro A B D e l ⟨i,_,a⟩ hl y
    obtain ⟨x,h⟩ := hl (i y)
    exact ⟨x,(congrArg e h).trans (congrFun a y)⟩
  · rintro A B D r e hr ⟨i,a,_⟩ x y h
    exact (congrFun a x).symm.trans ((congrArg i (hr _ _ h)).trans (congrFun a y))

end OMA.Aux_mo_421886

open OMA.S_mo_421886 OMA.Aux_mo_421886

theorem OMA.solution : type_of% @OMA.S_mo_421886.main := by
  refine ⟨?_, ⟨sets, fun X => ⟨fun h x y => h x y rfl, fun h x y _ => h x y⟩⟩,
    fun n => ⟨system n,trunc n⟩, collapse, ?_, ?_⟩
  · intro C L R H
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro A B f
      constructor
      · rintro ⟨i,a,b⟩
        constructor
        · apply left H
          intro X Y r u v _ e
          exact ⟨C.comp u i, by rw [C.assoc,a,C.comp_id],
            by rw [← C.assoc,e,C.assoc,b,C.comp_id]⟩
        · apply right H
          intro X Y l u v _ e
          exact ⟨C.comp i v, by rw [C.assoc,← e,← C.assoc,a,C.id_comp],
            by rw [← C.assoc,b,C.id_comp]⟩
      · rintro ⟨a,b⟩
        obtain ⟨d,h,_⟩ := H.lift f f (C.id A) (C.id B) a b (by rw [C.comp_id,C.id_comp])
        exact ⟨d,h⟩
    · intro A B D g f a b
      apply left H
      intro X Y r u v c e
      obtain ⟨d,⟨s,t⟩,_⟩ := H.lift f r u (C.comp v g) a c (by rw [C.assoc,e])
      obtain ⟨w,⟨j,k⟩,_⟩ := H.lift g r d v b c t
      exact ⟨w,by rw [← C.assoc,j,s],k⟩
    · intro A B D g f a b
      apply right H
      intro X Y l u v c e
      obtain ⟨d,⟨s,t⟩,_⟩ := H.lift l g (C.comp f u) v c b (by rw [← C.assoc,e])
      obtain ⟨w,⟨j,k⟩,_⟩ := H.lift l f u d c a s.symm
      exact ⟨w,j,by rw [C.assoc,k,t]⟩
    · intro A B M N l r i j a b c d e
      obtain ⟨u,⟨s,t⟩,q⟩ := H.lift l j i r a d e.symm
      obtain ⟨v,⟨w,z⟩,_⟩ := H.lift i r l j c b e
      exact ⟨u,⟨v,rigid H a b _ (by rw [C.assoc,s,w]) (by rw [← C.assoc,z,t]),
        rigid H c d _ (by rw [C.assoc,w,s]) (by rw [← C.assoc,t,z])⟩,s,t,q⟩
    · intro T X
      obtain ⟨M,l,r,a,b,_⟩ := H.factor (T.toTerm X)
      rw [T.toTerm_unique M r] at b
      refine ⟨M,l,b,?_⟩
      intro Y c f
      obtain ⟨g,⟨s,_⟩,q⟩ := H.lift l (T.toTerm Y) f (T.toTerm M) a c
        ((T.toTerm_unique X _).trans (T.toTerm_unique X _).symm)
      exact ⟨g,s,fun w h => q w h (T.toTerm_unique M _)⟩
  · apply (trunc _ _).mpr
    intro k hk
    have hn : k ≠ (0 : Int) := by omega
    have he : intAtZero.obj k = zeroAb := if_neg hn
    rw [he]
    exact fun _ => rfl
  · intro n h
    have e : (1 : Int) = 0 := collapse n intAtZero h 0 (1 : Int)
    omega
