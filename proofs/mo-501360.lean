import OMAStatements.S_mo_501360
import Mathlib

-- Problem: mo-501360
-- Upstream: https://mathoverflow.net/questions/501360
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_501360
open OMA.S_mo_501360
variable {C : SiteData} {F G H : PSh C}

def EqRep (F : PSh C) {T : C.Obj} (x y : F.sec T) : Prop :=
  ∃ (S : C.Obj) (p : C.Hom S T), C.IsClosedImm p ∧ F.res p x = F.res p y ∧
    ∀ (U : C.Obj) (u : C.Hom U T), F.res u x = F.res u y →
      ∃! a : C.Hom U S, C.comp a p = u

lemma criterion (f : PShHom F G) :
    IsSeparated f ↔ ∀ (T : C.Obj) (x y : F.sec T), f.app x = f.app y → EqRep F x y := by
  constructor
  · intro h T x y e
    obtain ⟨S,p,hp,z,hz,l⟩ := h T ⟨(x,y),e⟩
    have hx : z = F.res p x := congrArg (fun w => w.val.1) hz
    have hy : z = F.res p y := congrArg (fun w => w.val.2) hz
    refine ⟨S,p,hp,hx.symm.trans hy,?_⟩
    intro U u hu
    obtain ⟨a,ha,uniq⟩ := l U u (F.res u x) (Subtype.ext (Prod.ext rfl hu))
    refine ⟨a,ha.1,?_⟩
    intro b hb
    apply uniq b hb
    rw [hx, ← F.res_comp, hb]
  · intro h T s
    obtain ⟨S,p,hp,he,l⟩ := h T s.val.1 s.val.2 s.property
    refine ⟨S,p,hp,F.res p s.val.1,Subtype.ext (Prod.ext rfl he),?_⟩
    intro U u z hz
    have hx : z = F.res u s.val.1 := congrArg (fun w => w.val.1) hz
    have hy : z = F.res u s.val.2 := congrArg (fun w => w.val.2) hz
    obtain ⟨a,ha,uniq⟩ := l U u (hx.symm.trans hy)
    exact ⟨a,⟨ha,by rw [← F.res_comp, ha, hx]⟩,fun b hb _ => uniq b hb⟩

lemma cancelSep (f : PShHom F G) (g : PShHom G H)
    (h : IsSeparated (pshComp f g)) : IsSeparated f :=
  (criterion f).2 fun T x y e => (criterion _).1 h T x y (congrArg g.app e)

lemma composeSep (f : PShHom F G) (g : PShHom G H)
    (hf : IsSeparated f) (hg : IsSeparated g) : IsSeparated (pshComp f g) := by
  apply (criterion _).2
  intro T x y e
  obtain ⟨S,p,hp,ep,lp⟩ := (criterion g).1 hg T (f.app x) (f.app y) e
  obtain ⟨R,q,hq,eq,lq⟩ := (criterion f).1 hf S (F.res p x) (F.res p y)
    (by rw [f.nat, f.nat, ep])
  refine ⟨R,C.comp q p,C.closed_comp hq hp,by rw [F.res_comp,F.res_comp,eq],?_⟩
  intro U u hu
  obtain ⟨a,ha,ua⟩ := lp U u (by rw [← f.nat, ← f.nat, hu])
  obtain ⟨b,hb,ub⟩ := lq U a (by rw [← F.res_comp, ← F.res_comp, ha, hu])
  refine ⟨b,by dsimp only; rw [← C.comp_assoc,hb,ha],?_⟩
  intro c hc
  exact ub c (ua _ ((C.comp_assoc c q p).trans hc))

lemma baseSep (f : PShHom F H) (g : PShHom G H)
    (h : IsSeparated f) : IsSeparated (fiberProdSnd f g) := by
  apply (criterion _).2
  intro T x y e
  change x.val.2 = y.val.2 at e
  obtain ⟨S,p,hp,ep,l⟩ := (criterion f).1 h T x.val.1 y.val.1
    (x.property.trans ((congrArg g.app e).trans y.property.symm))
  exact ⟨S,p,hp,Subtype.ext (Prod.ext ep (congrArg (G.res p) e)),
    fun U u hu => l U u (congrArg (fun z => z.val.1) hu)⟩

def pullMap {A : PSh C} (j : PShHom A F) (f : PShHom F H) (g : PShHom G H) :
    PShHom (fiberProd (pshComp j f) g) (fiberProd f g) where
  app x := ⟨(j.app x.val.1,x.val.2),x.property⟩
  nat u s := Subtype.ext (Prod.ext (j.nat u s.val.1) rfl)

lemma pullOpen {A : PSh C} (j : PShHom A F) (f : PShHom F H) (g : PShHom G H)
    (h : RepIn (@C.IsOpenImm) j) : RepIn (@C.IsOpenImm) (pullMap j f g) := by
  intro T s
  obtain ⟨S,p,hp,z,hz,l⟩ := h T s.val.1
  have ez : f.app (j.app z) = g.app (G.res p s.val.2) := by
    rw [hz,f.nat,g.nat,s.property]
  refine ⟨S,p,hp,⟨(z,G.res p s.val.2),ez⟩,Subtype.ext (Prod.ext hz rfl),?_⟩
  intro U u x hx
  have ex : j.app x.val.1 = F.res u s.val.1 := congrArg (fun w => w.val.1) hx
  have ey : x.val.2 = G.res u s.val.2 := congrArg (fun w => w.val.2) hx
  obtain ⟨a,⟨ha,hz'⟩,uniq⟩ := l U u x.val.1 ex
  have e : G.res a (G.res p s.val.2) = x.val.2 := by rw [← G.res_comp,ha,ey]
  exact ⟨a,⟨ha,Subtype.ext (Prod.ext hz' e)⟩,
    fun b hb he => uniq b hb (congrArg (fun w => w.val.1) he)⟩

def pullCover (c : OpenCover F) (f : PShHom F H) (g : PShHom G H) :
    OpenCover (fiberProd f g) where
  Idx := c.Idx
  U i := fiberProd (pshComp (c.map i) f) g
  map i := pullMap (c.map i) f g
  rep_open i := pullOpen _ _ _ (c.rep_open i)
  covers T s := by
    obtain ⟨ι,v,hv,l⟩ := c.covers T s.val.1
    refine ⟨ι,v,hv,?_⟩
    intro a
    obtain ⟨i,w,hw⟩ := l a
    have e : f.app ((c.map i).app w) = g.app (G.res (v a).2 s.val.2) := by
      rw [hw,f.nat,g.nat,s.property]
    exact ⟨i,⟨(w,G.res (v a).2 s.val.2),e⟩,Subtype.ext (Prod.ext hw rfl)⟩

def single (F : PSh C) : OpenCover F where
  Idx := Unit
  U _ := F
  map _ := ⟨fun x => x,fun _ _ => rfl⟩
  rep_open _ := by
    intro T s
    refine ⟨T,C.id T,C.open_id T,s,(F.res_id s).symm,?_⟩
    intro U u x hx
    exact ⟨u,⟨C.comp_id u,hx.symm⟩,fun b hb _ => (C.comp_id b).symm.trans hb⟩
  covers T s := ⟨Unit,_,C.cover_id T,fun _ => ⟨(),s,(F.res_id s).symm⟩⟩

def exampleSite : SiteData where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsOpenImm _ := True
  IsClosedImm _ := False
  open_id _ := trivial
  closed_comp h _ := h
  IsCover _ := True
  cover_id _ := trivial

def emptyCover : OpenCover (terminalPSh exampleSite) where
  Idx := Empty
  U := Empty.elim
  map := fun i => Empty.elim i
  rep_open := fun i => Empty.elim i
  covers _ _ := ⟨Empty,Empty.elim,trivial,fun i => Empty.elim i⟩

end OMA.Aux_mo_501360

open OMA.S_mo_501360 OMA.Aux_mo_501360 in
theorem OMA.solution : type_of% @OMA.S_mo_501360.main := by
  refine ⟨fun _ _ _ _ => cancelSep,?_,?_,?_,fun _ _ _ _ => baseSep,?_,
    fun _ _ _ _ => composeSep,?_,?_⟩
  · intro C F G f h
    exact cancelSep f (toTerminal G) h
  · rintro C F G f ⟨c,h⟩
    exact ⟨c,fun i => cancelSep (pshComp (c.map i) f) (toTerminal G) (h i)⟩
  · intro C F G f h
    exact ⟨single F,fun _ => h⟩
  · rintro C F G G' f g ⟨c,h⟩
    exact ⟨pullCover c f g,fun i => baseSep (pshComp (c.map i) f) g (h i)⟩
  · rintro C F G H f g ⟨c,h⟩
    exact ⟨c,fun i => cancelSep (pshComp (c.map i) f) g (h i)⟩
  · refine ⟨exampleSite,terminalPSh exampleSite,⟨emptyCover,fun i => Empty.elim i⟩,?_⟩
    intro h
    obtain ⟨_,_,hp,_⟩ := h () ⟨((),()),rfl⟩
    exact hp
