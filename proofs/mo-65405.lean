import OMAStatements.S_mo_65405
import Mathlib

-- Problem: mo-65405
-- Upstream: https://mathoverflow.net/questions/65405
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_65405
namespace OMA.Aux_mo_65405
universe u
def induced {C D : Cat.{u}} (R : Functor C D) (h : PreservesPullbacks R)
    (J : SingletonPretop D) : SingletonPretop C where
  Cov := pullbackCov R J
  iso_mem f hf := by
    obtain ⟨g,a,b⟩ := hf
    exact J.iso_mem _ ⟨R.map g, by rw [← R.map_comp,a,R.map_id],
      by rw [← R.map_comp,b,R.map_id]⟩
  comp_mem := by
    intro X Y Z f g a b
    unfold pullbackCov
    rw [R.map_comp]
    exact J.comp_mem a b
  pullback_mem a b := J.pullback_mem a (h b)

section
variable {X Y Z P : TopSpace.{u}}
lemma ce {f g : ContMap X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma localO {U : X.Carrier → Prop}
    (h : ∀ x, U x → ∃ V, X.IsOpen V ∧ V x ∧ ∀ z, V z → U z) : X.IsOpen U := by
  let S := fun V => X.IsOpen V ∧ ∀ z, V z → U z
  have e : U = fun x => ∃ V, S V ∧ V x := by
    funext x
    exact propext ⟨fun a => by
      obtain ⟨V,b,c,d⟩ := h x a
      exact ⟨V,⟨b,d⟩,c⟩, fun ⟨_,b,c⟩ => b.2 x c⟩
  rw [e]
  exact X.isOpen_sUnion S fun _ a => a.1

def inc (X : TopSpace.{u}) (U : X.Carrier → Prop) : ContMap (subspaceTop X U) X :=
  ⟨Subtype.val, fun V h => ⟨V,h,fun _ => Iff.rfl⟩⟩
def restrictMap (f : ContMap X Y) (V : Y.Carrier → Prop) :
    ContMap (subspaceTop X (fun x => V (f.toFun x))) (subspaceTop Y V) :=
  ⟨fun x => ⟨f.toFun x.val,x.property⟩, fun _ ⟨U,h,e⟩ =>
    ⟨_,f.continuous U h,fun x => e ⟨_,x.property⟩⟩⟩

lemma sectionSplit {f : ContMap X Y} (s : ContMap Y X)
    (e : TopCat.comp f s = TopCat.id Y) : IsLocallySplit f :=
  fun _ => ⟨_,Y.isOpen_univ,trivial,TopCat.comp s (inc Y _),
    fun v => congrArg (fun k : ContMap Y Y => k.toFun v.val) e⟩

lemma splitComp {f : ContMap X Y} {g : ContMap Y Z}
    (a : IsLocallySplit f) (b : IsLocallySplit g) : IsLocallySplit (TopCat.comp g f) := by
  intro z
  obtain ⟨V,hv,v,s,hs⟩ := b z
  obtain ⟨U,hu,u,t,ht⟩ := a (s.toFun ⟨z,v⟩)
  obtain ⟨W,hw,e⟩ := s.continuous U hu
  let r : ContMap (subspaceTop Z (fun z => V z ∧ W z))
      (subspaceTop (subspaceTop Z V) (fun x => U (s.toFun x))) :=
    ⟨fun x => ⟨⟨x.val,x.property.1⟩,(e _).mpr x.property.2⟩, by
      rintro _ ⟨_,⟨A,hA,h⟩,k⟩
      exact ⟨A,hA,fun x => (k _).trans (h _)⟩⟩
  refine ⟨_,Z.isOpen_inter V W hv hw,⟨v,(e ⟨z,v⟩).mp u⟩,
    TopCat.comp t (TopCat.comp (restrictMap s U) r),fun x => ?_⟩
  exact (congrArg g.toFun (ht ((restrictMap s U).toFun (r.toFun x)))).trans (hs _)

lemma splitPB {f : ContMap X Y} {g : ContMap Z Y} {p : ContMap P X} {q : ContMap P Z}
    (a : IsLocallySplit f) (b : IsPullback TopCat f g p q) : IsLocallySplit q := by
  intro z
  obtain ⟨V,hv,v,s,hs⟩ := a (g.toFun z)
  obtain ⟨t,⟨_,e⟩,_⟩ := b.2 (TopCat.comp s (restrictMap g V))
    (inc Z (fun x => V (g.toFun x))) (ce fun x => hs ((restrictMap g V).toFun x))
  exact ⟨_,g.continuous V hv,v,t,fun x => congrArg (fun k => ContMap.toFun k x) e⟩

def splitJ : SingletonPretop TopCat.{u} where
  Cov := IsLocallySplit
  iso_mem _ := fun ⟨s,_,e⟩ => sectionSplit s e
  comp_mem := splitComp
  pullback_mem := splitPB

def pt : TopSpace.{u} :=
  ⟨PUnit,fun _ => True,trivial,fun _ _ _ _ => trivial,fun _ _ => trivial⟩
def point (x : X.Carrier) : ContMap pt X := ⟨fun _ => x,fun _ _ => trivial⟩
lemma atPt {f g : ContMap X Y} (h : f = g) (x : X.Carrier) : f.toFun x = g.toFun x :=
  congrArg (fun k : ContMap X Y => k.toFun x) h

def rect (p : ContMap P X) (q : ContMap P Z) : TopSpace.{u} where
  Carrier := P.Carrier
  IsOpen U := ∀ w, U w → ∃ A B, X.IsOpen A ∧ Z.IsOpen B ∧ A (p.toFun w) ∧
    B (q.toFun w) ∧ ∀ t, A (p.toFun t) → B (q.toFun t) → U t
  isOpen_univ _ _ := ⟨_,_,X.isOpen_univ,Z.isOpen_univ,trivial,trivial,fun _ _ _ => trivial⟩
  isOpen_inter _ _ a b w h := by
    obtain ⟨A,B,c,d,e,i,j⟩ := a w h.1
    obtain ⟨C,D,k,l,m,n,o⟩ := b w h.2
    exact ⟨_,_,X.isOpen_inter A C c k,Z.isOpen_inter B D d l,⟨e,m⟩,⟨i,n⟩,
      fun t r s => ⟨j t r.1 s.1,o t r.2 s.2⟩⟩
  isOpen_sUnion S h w hw := by
    obtain ⟨U,u,v⟩ := hw
    obtain ⟨A,B,c,d,e,i,j⟩ := h U u w v
    exact ⟨A,B,c,d,e,i,fun t r s => ⟨U,u,j t r s⟩⟩

lemma opPB {f : ContMap X Y} {g : ContMap Z Y} {p : ContMap P X} {q : ContMap P Z}
    (a : IsOpenSurj f) (b : IsPullback TopCat f g p q) : IsOpenSurj q := by
  have lift : ∀ x z, f.toFun x = g.toFun z → ∃ w, p.toFun w = x ∧ q.toFun w = z := by
    intro x z h
    obtain ⟨t,⟨r,s⟩,_⟩ := b.2 (point x) (point z) (ce fun _ => h)
    exact ⟨t.toFun PUnit.unit,atPt r _,atPt s _⟩
  constructor
  · intro z
    obtain ⟨x,h⟩ := a.1 (g.toFun z)
    obtain ⟨w,_,e⟩ := lift x z h
    exact ⟨w,e⟩
  intro U hu
  let l : ContMap (rect p q) X := ⟨p.toFun,fun A h _ v =>
    ⟨A,_,h,Z.isOpen_univ,v,trivial,fun _ i _ => i⟩⟩
  let r : ContMap (rect p q) Z := ⟨q.toFun,fun B h _ v =>
    ⟨_,B,X.isOpen_univ,h,trivial,v,fun _ _ i => i⟩⟩
  obtain ⟨t,⟨i,j⟩,_⟩ := b.2 l r (ce fun w => atPt b.1 w)
  have he (w : P.Carrier) : t.toFun w = w := by
    obtain ⟨s,_,uniq⟩ := b.2 (point (p.toFun w)) (point (q.toFun w))
      (ce fun _ => atPt b.1 w)
    exact atPt ((uniq (point (t.toFun w)) ⟨ce fun _ => atPt i w,ce fun _ => atPt j w⟩).trans
      (uniq (point w) ⟨rfl,rfl⟩).symm) PUnit.unit
  apply localO
  rintro _ ⟨w,v,rfl⟩
  obtain ⟨A,B,c,d,e,k,m⟩ := t.continuous U hu w (by change U (t.toFun w); rwa [he])
  refine ⟨_,Z.isOpen_inter B _ d (g.continuous _ (a.2 A c)),⟨k,_,e,atPt b.1 w⟩,?_⟩
  rintro z ⟨hz,x,hx,h⟩
  obtain ⟨y,u,v⟩ := lift x z h
  exact ⟨t.toFun y,m y (u.symm ▸ hx) (v.symm ▸ hz),(atPt j y).trans v⟩

lemma isoOp {f : ContMap X Y} (a : IsIso TopCat f) : IsOpenSurj f := by
  obtain ⟨s,i,j⟩ := a
  refine ⟨fun y => ⟨_,atPt j y⟩,fun U h => ?_⟩
  have e : (fun y => ∃ x, U x ∧ f.toFun x = y) = fun y => U (s.toFun y) := by
    funext y
    apply propext
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (show s.toFun (f.toFun x) = x from atPt i x).symm ▸ hx
    · exact fun v => ⟨_,v,atPt j y⟩
  rw [e]
  exact s.continuous U h

def opJ : SingletonPretop TopCat.{u} where
  Cov := IsOpenSurj
  iso_mem _ := isoOp
  pullback_mem := opPB
  comp_mem := by
    intro X Y Z f g a b
    constructor
    · intro z
      obtain ⟨y,rfl⟩ := b.1 z
      obtain ⟨x,rfl⟩ := a.1 y
      exact ⟨x,rfl⟩
    intro U h
    convert b.2 _ (a.2 U h) using 1
    funext z
    apply propext
    constructor
    · exact fun ⟨x,v,e⟩ => ⟨_,⟨x,v,rfl⟩,e⟩
    · rintro ⟨_,⟨x,v,rfl⟩,e⟩
      exact ⟨x,v,e⟩

def LI (f : ContMap X Y) : Prop :=
  ∀ x, ∃ U, X.IsOpen U ∧ U x ∧ ∀ a b, U a → U b → f.toFun a = f.toFun b → a = b

lemma lh {f : ContMap X Y} : IsLocalHomeoSurj f ↔ IsOpenSurj f ∧ LI f := by
  constructor
  · intro h
    refine ⟨⟨h.1,fun W hw => ?_⟩,fun x => ?_⟩
    · apply localO
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨U,V,_,u,v,m,s,_,r,l⟩ := h.2 x
      obtain ⟨A,a,e⟩ := s.continuous W hw
      refine ⟨_,Y.isOpen_inter V A v a,⟨m x u,(e ⟨_,m x u⟩).mp ?_⟩,
        fun y hy => ⟨_,(e ⟨y,hy.1⟩).mpr hy.2,r _⟩⟩
      change W (s.toFun _)
      rwa [l x u]
    · obtain ⟨U,V,c,u,_,m,s,_,_,l⟩ := h.2 x
      refine ⟨U,c,u,fun a b i j e => ?_⟩
      exact (l a i (m a i)).symm.trans
        ((congrArg s.toFun (Subtype.ext e)).trans (l b j (m b j)))
  rintro ⟨a,b⟩
  refine ⟨a.1,fun x => ?_⟩
  obtain ⟨U,h,u,i⟩ := b x
  let V := fun y => ∃ z, U z ∧ f.toFun z = y
  have pick (y : {y // V y}) : ∃ z, U z ∧ f.toFun z = y.val := y.property
  choose s hs es using pick
  have cont : ∀ W, X.IsOpen W → (subspaceTop Y V).IsOpen (fun y => W (s y)) := by
    intro W hw
    refine ⟨_,a.2 _ (X.isOpen_inter U W h hw),fun y => ⟨fun k => ⟨_,⟨hs y,k⟩,es y⟩,?_⟩⟩
    rintro ⟨z,⟨v,w⟩,e⟩
    rwa [i _ _ (hs y) v ((es y).trans e.symm)]
  exact ⟨U,V,h,u,a.2 U h,fun z v => ⟨z,v,rfl⟩,⟨s,cont⟩,hs,es,
    fun z v w => i _ _ (hs ⟨_,w⟩) v (es _)⟩

lemma lhSplit {f : ContMap X Y} (h : IsLocalHomeoSurj f) : IsLocallySplit f := by
  intro y
  obtain ⟨x,rfl⟩ := h.1 y
  obtain ⟨_,V,_,u,v,m,s,_,r,_⟩ := h.2 x
  exact ⟨V,v,m x u,s,r⟩

def lhJ : SingletonPretop TopCat.{u} where
  Cov := IsLocalHomeoSurj
  iso_mem f h := by
    refine lh.mpr ⟨isoOp h,?_⟩
    obtain ⟨s,e,_⟩ := h
    exact fun _ => ⟨_,TopSpace.isOpen_univ _,trivial,fun a b _ _ k =>
      (atPt e a).symm.trans ((congrArg s.toFun k).trans (atPt e b))⟩
  comp_mem := by
    intro X Y Z f g h k
    obtain ⟨a,b⟩ := lh.mp h
    obtain ⟨c,d⟩ := lh.mp k
    refine lh.mpr ⟨opJ.comp_mem a c,fun x => ?_⟩
    obtain ⟨U,u,v,i⟩ := b x
    obtain ⟨V,w,r,j⟩ := d (f.toFun x)
    exact ⟨_,TopSpace.isOpen_inter X U _ u (f.continuous V w),⟨v,r⟩,
      fun y z l m e => i y z l.1 m.1 (j _ _ l.2 m.2 e)⟩
  pullback_mem := by
    intro X Y Z P f g p q h k
    obtain ⟨a,b⟩ := lh.mp h
    refine lh.mpr ⟨opPB a k,fun x => ?_⟩
    obtain ⟨U,u,v,i⟩ := b (p.toFun x)
    refine ⟨_,p.continuous U u,v,fun y z l m e => ?_⟩
    have d := i _ _ l m ((atPt k.1 y).trans ((congrArg g.toFun e).trans (atPt k.1 z).symm))
    obtain ⟨_,_,uniq⟩ := k.2 (point (p.toFun z)) (point (q.toFun z)) (ce fun _ => atPt k.1 z)
    exact atPt ((uniq (point y) ⟨ce fun _ => d,ce fun _ => e⟩).trans
      (uniq (point z) ⟨rfl,rfl⟩).symm) PUnit.unit
end

def upper (T : Type) (r : T → T → Prop) : TopSpace.{0} where
  Carrier := T
  IsOpen U := ∀ a b, r a b → U a → U b
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter _ _ h k a b e u := ⟨h a b e u.1,k a b e u.2⟩
  isOpen_sUnion _ h a b e := fun ⟨U,v,w⟩ => ⟨U,v,h U v a b e w⟩

abbrev two := upper Bool (fun _ _ => True)

lemma ex1 : ∃ (X Y : TopSpace.{0}) (f : ContMap X Y), IsLocallySplit f ∧ ¬ IsOpenSurj f := by
  let X := upper (Bool × Bool) (fun a b => a.1 = b.1 ∧ a.1 = false)
  let f : ContMap X two := ⟨Prod.snd,fun _ h _ _ _ => h _ _ trivial⟩
  let s : ContMap two X := ⟨fun b => (false,b),fun _ h a b _ =>
    h (false,a) (false,b) ⟨rfl,rfl⟩⟩
  refine ⟨X,two,f,sectionSplit s rfl,fun h => ?_⟩
  have k := h.2 (fun p => p = (true,true)) (by
    rintro _ _ ⟨_,e⟩ rfl
    contradiction)
  obtain ⟨_,rfl,e⟩ := k true false trivial ⟨_,rfl,rfl⟩
  contradiction

lemma ex2 : ∃ (X Y : TopSpace.{0}) (f : ContMap X Y), IsOpenSurj f ∧ ¬ IsLocallySplit f := by
  let X := upper Nat (· ≤ ·)
  let f : ContMap X two := ⟨fun (n : Nat) => decide (n % 2 = 1),fun _ h _ _ _ => h _ _ trivial⟩
  have next (n : Nat) (b : Bool) : ∃ m : Nat, n ≤ m ∧ f.toFun m = b := by
    cases b
    · exact ⟨2*n,by omega,by simp [f]; rfl⟩
    · exact ⟨2*n+1,by omega,by simp [f, Nat.add_mod]; rfl⟩
  refine ⟨X,two,f,⟨?_,?_⟩,?_⟩
  · intro y
    obtain ⟨m,_,h⟩ := next 0 y
    exact ⟨m,h⟩
  · rintro U h _ b _ ⟨n,v,_⟩
    obtain ⟨m,i,j⟩ := next n b
    exact ⟨m,h n m i v,j⟩
  intro h
  obtain ⟨V,v,w,s,e⟩ := h false
  let a : {x // V x} := ⟨false,w⟩
  let b : {x // V x} := ⟨true,v false true trivial w⟩
  have le (x y : {x // V x}) : Nat.le (s.toFun x) (s.toFun y) := by
    obtain ⟨U,u,k⟩ := s.continuous (fun n => Nat.le (s.toFun x) n)
      (fun _ _ i j => Nat.le_trans j i)
    exact (k y).mpr (u _ _ trivial ((k x).mp (Nat.le_refl _)))
  have eq : false = true := (e a).symm.trans
    ((congrArg f.toFun (Nat.le_antisymm (le a b) (le b a))).trans (e b))
  contradiction

section
variable {X Y Z P : OMA.S_mo_65405.SSet.{u}}
lemma se {f g : SSetHom X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun n => funext (h n)

lemma atS {f g : SSetHom X Y} (h : f = g) (n) (x : X.obj n) : f.app n x = g.app n x :=
  congrArg (fun k : SSetHom X Y => k.app n x) h

def test (n : Nat) : OMA.S_mo_65405.SSet.{u} where
  obj m := MonoMap n m → ULift.{u} Prop
  map a p b := p (a.comp b)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def probe (n : Nat) (p : Y.obj n → Prop) : SSetHom Y (test n) where
  app _ y a := ⟨p (Y.map a y)⟩
  natural a y := by
    funext b
    change ULift.up (p (Y.map b (Y.map a y))) = ULift.up (p (Y.map (a.comp b) y))
    rw [Y.map_comp]

lemma epi (f : SSetHom X Y) :
    IsEpi SSetCat f ↔ ∀ n y, ∃ x, f.app n x = y := by
  constructor
  · intro h n y
    have e := h (probe n (fun z => ∃ x, f.app n x = z)) (probe n (fun _ => True))
      (se fun m x => by
        funext a
        exact congrArg ULift.up (propext (iff_true_intro
          (show ∃ t, f.app n t = Y.map a (f.app m x) from ⟨_,f.natural a x⟩))))
    have k := congrArg (fun p : MonoMap n n → ULift.{u} Prop => (p (MonoMap.id n)).down)
      (atS e n y)
    change (∃ x, f.app n x = Y.map (MonoMap.id n) y) = True at k
    rwa [Y.map_id,eq_iff_iff,iff_true] at k
  intro h Z g k e
  apply se
  intro n y
  obtain ⟨x,rfl⟩ := h n y
  exact atS e n x

def simplex (n : Nat) : OMA.S_mo_65405.SSet.{u} where
  obj m := ULift.{u} (MonoMap m n)
  map a p := ⟨p.down.comp a⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def elem (n : Nat) (x : X.obj n) : SSetHom (simplex n) X where
  app _ a := X.map a.down x
  natural _ _ := X.map_comp _ _ _

def epiJ : SingletonPretop SSetCat.{u} where
  Cov := IsEpi SSetCat
  iso_mem f h := by
    obtain ⟨s,_,e⟩ := h
    exact (epi f).mpr fun n y => ⟨_,atS e n y⟩
  comp_mem := by
    intro X Y Z f g a b W i j e
    exact b i j (a _ _ e)
  pullback_mem := by
    intro X Y Z P f g p q a b
    apply (epi q).mpr
    intro n z
    obtain ⟨x,e⟩ := (epi f).mp a n (g.app n z)
    obtain ⟨t,⟨_,k⟩,_⟩ := b.2 (elem n x) (elem n z) (se fun m i =>
      (f.natural i.down x).trans ((congrArg _ e).trans (g.natural i.down z).symm))
    exact ⟨_,(atS k n ⟨MonoMap.id n⟩).trans (OMA.S_mo_65405.SSet.map_id Z n z)⟩

lemma sub (J : SingletonPretop SSetCat.{u}) :
    IsSubcanonical J ↔ ∀ {X Y} (f : SSetHom X Y), J.Cov f → IsEpi SSetCat f := by
  constructor
  · intro h X Y f a Z g k e
    have d : SSetCat.comp (SSetCat.comp g f) (ssetKernelP1 f) =
        SSetCat.comp (SSetCat.comp g f) (ssetKernelP2 f) :=
      se fun n x => congrArg (g.app n) x.property
    obtain ⟨_,_,uniq⟩ := h f a _ d
    exact (uniq g rfl).trans (uniq k e.symm).symm
  intro h X Y Z f a k e
  have ep : IsEpi SSetCat f := h f a
  choose s hs using (epi f).mp ep
  have d (n) (x : X.obj n) : k.app n (s n (f.app n x)) = k.app n x :=
    atS e n ⟨(_,x),hs n _⟩
  have nat : ∀ {m n} (i : MonoMap m n) (y : Y.obj n),
      k.app m (s m (Y.map i y)) = Z.map i (k.app n (s n y)) := by
    intro m n i y
    have t := d m (X.map i (s n y))
    rw [f.natural,hs,k.natural] at t
    exact t
  let g : SSetHom Y Z := ⟨fun n y => k.app n (s n y),nat⟩
  have eg : SSetCat.comp g f = k := se d
  exact ⟨g,eg,fun r er => ep r g (er.trans eg.symm)⟩

def snd (X Y : OMA.S_mo_65405.SSet.{u}) : SSetHom (ssetProd X Y) Y :=
  ⟨fun _ p => p.2,fun _ _ => rfl⟩
lemma prodS (X Y : OMA.S_mo_65405.SSet.{u}) :
    IsProduct SSetCat (ssetFst X Y) (snd X Y) := by
  intro W f g
  let t : SSetHom W (ssetProd X Y) :=
    ⟨fun n x => (f.app n x,g.app n x),fun i x => Prod.ext (f.natural i x) (g.natural i x)⟩
  exact ⟨t,⟨rfl,rfl⟩,fun _ e => se fun n x => Prod.ext (atS e.1 n x) (atS e.2 n x)⟩
end

def constMap (X : TopSpace.{u}) {Y : TopSpace.{u}} (y : Y.Carrier) : ContMap X Y :=
  ⟨fun _ => y,fun _ _ => localO fun _ h => ⟨_,X.isOpen_univ,trivial,fun _ _ => h⟩⟩

lemma productT {X Y P : TopSpace.{u}} {p : ContMap P X} {q : ContMap P Y}
    (h : IsProduct TopCat p q) (ne : Nonempty Y.Carrier) :
    IsOpenSurj p ∧ IsLocallySplit p := by
  obtain ⟨y⟩ := ne
  obtain ⟨s,⟨e,_⟩,_⟩ := h (TopCat.id X) (constMap X y)
  refine ⟨?_,sectionSplit s e⟩
  let f : ContMap Y pt := constMap Y PUnit.unit
  let g : ContMap X pt := constMap X PUnit.unit
  have a : IsOpenSurj f :=
    ⟨fun _ => ⟨y,rfl⟩,fun _ _ => trivial⟩
  apply opPB (g := g) (p := q) a
  refine ⟨rfl,?_⟩
  intro W i j _
  obtain ⟨t,⟨b,c⟩,k⟩ := h j i
  exact ⟨t,⟨c,b⟩,fun w d => k w ⟨d.2,d.1⟩⟩

end OMA.Aux_mo_65405

open OMA.Aux_mo_65405

theorem OMA.solution : type_of% @OMA.S_mo_65405.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro C D R h J
    exact ⟨induced R h J,fun _ => Iff.rfl⟩
  · exact ⟨⟨opJ,fun _ => Iff.rfl⟩,⟨splitJ,fun _ => Iff.rfl⟩,⟨lhJ,fun _ => Iff.rfl⟩,
      fun _ h => ⟨(lh.mp h).1,lhSplit h⟩,ex1,ex2⟩
  · exact ⟨epi,⟨epiJ,fun _ => Iff.rfl⟩,sub⟩
  intro R h
  refine ⟨induced R h opJ,induced R h splitJ,induced R h lhJ,
    fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,?_,?_,?_⟩
  · rintro X Y f ⟨s,e⟩
    exact sectionSplit (f := R.map f) (R.map s) (by rw [← R.map_comp,e,R.map_id])
  · intro hp hn B F a
    exact productT (hp (prodS B F)) (hn F a)
  intro r
  constructor
  · apply (sub _).mpr
    intro X Y f a
    exact (epi f).mpr (r f (show IsOpenSurj (R.map f) from a).1)
  apply (sub _).mpr
  intro X Y f a
  apply (epi f).mpr
  apply r f
  intro y
  obtain ⟨_,_,v,s,e⟩ := (show IsLocallySplit (R.map f) from a) y
  exact ⟨_,e ⟨y,v⟩⟩
