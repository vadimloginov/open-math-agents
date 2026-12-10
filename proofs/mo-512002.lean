import OMAStatements.S_mo_512002
import Mathlib

-- Problem: mo-512002
-- Upstream: https://mathoverflow.net/questions/512002
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_512002

open OMA.S_mo_512002

private theorem hom_ext {C : SmallCat} {X Y : Presheaf C} {f g : PShHom X Y}
    (h : ∀ A x, f.app A x = g.app A x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun A => funext (h A)

def pshUniversal {J C : SmallCat} (D : Functor J C) :
    IsPShColimit (yonedaColimCocone D) where
  factor := fun {Y} d =>
    { app := fun A => Quotient.lift (fun p => (d.leg p.1).app A p.2) (by
        intro p q h
        induction h with
        | step u f =>
          have hh := congrArg (fun v : PShHom _ Y => v.app A f) (d.comm u)
          exact hh.symm
        | symm _ ih => exact ih.symm
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
      naturality := by
        intro A B f x
        induction x using Quotient.ind with
        | _ p => exact (d.leg p.1).naturality f p.2 }
  factor_comm := by
    intro Y d j
    apply hom_ext
    intro A f
    rfl
  uniq := by
    intro Y d f hf
    apply hom_ext
    intro A x
    induction x using Quotient.ind with
    | _ p =>
      exact congrArg (fun v : PShHom _ Y => v.app A p.2) (hf p.1)

def transferFiltered {K : SmallCat → Type} {C J : SmallCat}
    (hp : YonedaColimPreservesFiltered K C) (hj : IsFilteredBy K J)
    (D : Functor J C) : IsFilteredBy K (ElemCat (yonedaColim D)) := by
  intro I hi F
  rcases hp hj D hi F with ⟨j, legs, hl, hc⟩
  refine ⟨⟨D.obj j, Quotient.mk _ ⟨j, C.id (D.obj j)⟩⟩, ?_⟩
  refine { leg := fun i => ⟨legs i, ?_⟩, comm := ?_ }
  · change Quotient.mk (yonedaColimSetoid D (F.obj i).1) ⟨j, C.comp (legs i) (C.id (D.obj j))⟩ = _
    erw [C.comp_id]
    exact hl i
  · intro i k u
    apply Subtype.ext
    exact hc u

private theorem splitAbsorb {C : SmallCat} {A : C.Obj} {e : C.Hom A A}
    (s : IdempotentSplit e) : C.comp e s.retract = s.retract := by
  calc
    C.comp e s.retract = C.comp (C.comp s.retract s.section_) s.retract :=
      congrArg (fun f => C.comp f s.retract) s.retr_sect.symm
    _ = C.comp s.retract (C.comp s.section_ s.retract) := C.comp_assoc _ _ _
    _ = C.comp s.retract (C.id s.target) := congrArg (C.comp s.retract) s.sect_retr
    _ = s.retract := C.comp_id _

def representSelf {C : SmallCat} (X : Presheaf C) (hs : HasSplitIdempotents C)
    (hc : HasSelfCocone (ElemCat X)) : IsRepresentable X := by
  let p := hc.1
  let t := hc.2
  let e : C.Hom p.1 p.1 := (t.leg p).1
  have he : C.comp e e = e := congrArg Subtype.val (t.comm (t.leg p))
  let s := hs e he
  let y : X.obj s.target := X.map s.section_ p.2
  have naturalLeg : ∀ (A B : C.Obj) (f : C.Hom A B) (b : X.obj B),
      C.comp f (t.leg ⟨B,b⟩).1 = (t.leg ⟨A,X.map f b⟩).1 := by
    intro A B f b
    exact congrArg Subtype.val (t.comm (show (ElemCat X).Hom ⟨A,X.map f b⟩ ⟨B,b⟩ from ⟨f,rfl⟩))
  refine ⟨s.target, { hom := (yonedaEquiv s.target X).symm y, inv := ?_, hom_inv := ?_, inv_hom := ?_ }⟩
  · refine { app := fun A a => C.comp (t.leg ⟨A,a⟩).1 s.retract, naturality := ?_ }
    intro A B f b
    change C.comp (t.leg ⟨A,X.map f b⟩).1 s.retract =
      C.comp f (C.comp (t.leg ⟨B,b⟩).1 s.retract)
    erw [← C.comp_assoc, naturalLeg] <;> rfl
  · apply hom_ext
    intro A f
    change C.comp (t.leg ⟨A,X.map f y⟩).1 s.retract = f
    have h₁ : (t.leg ⟨A,X.map f y⟩).1 = C.comp (C.comp f s.section_) e := by
      change (t.leg ⟨A,X.map f (X.map s.section_ p.2)⟩).1 = _
      erw [← X.map_comp, ← naturalLeg] <;> rfl
    erw [h₁, C.comp_assoc, splitAbsorb s, C.comp_assoc, s.sect_retr, C.comp_id]
  · apply hom_ext
    intro A a
    change X.map (C.comp (t.leg ⟨A,a⟩).1 s.retract) y = a
    change X.map (C.comp (t.leg ⟨A,a⟩).1 s.retract) (X.map s.section_ p.2) = a
    erw [X.map_comp, ← X.map_comp s.retract, s.retr_sect]
    have h : X.map e p.2 = p.2 := (t.leg p).2
    erw [h]
    exact (t.leg ⟨A,a⟩).2

def coconeToPsh {J C : SmallCat} {D : Functor J C} {B : C.Obj}
    (d : Cocone D B) : PShCocone D (yo C B) where
  leg := fun j => yoMap (d.leg j)
  comm := by
    intro j k u
    apply hom_ext
    intro A f
    change C.comp (C.comp f (D.map u)) (d.leg k) = C.comp f (d.leg j)
    erw [C.comp_assoc, d.comm u]

def representColimit {J C : SmallCat} (D : Functor J C)
    (r : IsRepresentable (yonedaColim D)) : ColimitCocone D := by
  let t (j : J.Obj) : C.Hom (D.obj j) r.rep :=
    r.iso.inv.app _ ((yonedaColimCocone D).leg j |>.app _ (C.id _))
  let c : Cocone D r.rep :=
    { leg := t
      comm := by
        intro j k u
        dsimp [t]
        have h := r.iso.inv.naturality (D.map u)
          ((yonedaColimCocone D).leg k |>.app _ (C.id _))
        change _ = C.comp (D.map u) _ at h
        erw [← h]
        congr 1
        change Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨k, C.comp (D.map u) (C.id _)⟩ = Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨j,C.id _⟩
        erw [C.comp_id]
        apply Quotient.sound
        have hh := (YonedaColimRel.step u (C.id (D.obj j))).symm
        erw [C.id_comp] at hh
        exact hh }
  have iso_left (A : C.Obj) (f : C.Hom A r.rep) :
      r.iso.inv.app A (r.iso.hom.app A f) = f :=
    congrArg (fun v : PShHom (yo C r.rep) (yo C r.rep) => v.app A f) r.iso.hom_inv
  have iso_right (A : C.Obj) (x : (yonedaColim D).obj A) :
      r.iso.hom.app A (r.iso.inv.app A x) = x :=
    congrArg (fun v : PShHom _ _ => v.app A x) r.iso.inv_hom
  let fac {B : C.Obj} (d : Cocone D B) : C.Hom r.rep B :=
    ((pshUniversal D).factor (coconeToPsh d)).app r.rep (r.iso.hom.app r.rep (C.id r.rep))
  have fac_eq {B : C.Obj} (d : Cocone D B) (j : J.Obj) :
      C.comp (t j) (fac d) = d.leg j := by
    let F := (pshUniversal D).factor (coconeToPsh d)
    have hf := F.naturality (t j) (r.iso.hom.app r.rep (C.id r.rep))
    change _ = C.comp (t j) (fac d) at hf
    erw [← hf]
    have hh := r.iso.hom.naturality (t j) (C.id r.rep)
    change r.iso.hom.app _ (C.comp (t j) (C.id r.rep)) = _ at hh
    erw [C.comp_id] at hh
    erw [← hh, iso_right]
    change C.comp (C.id _) (d.leg j) = _
    exact C.id_comp _
  refine ⟨r.rep,c, { factor := @fac, factor_comm := fac_eq, uniq := ?_ }⟩
  intro B d f hf
  have hFactor : pshComp r.iso.inv (yoMap f) = (pshUniversal D).factor (coconeToPsh d) := by
    apply (pshUniversal D).uniq
    intro j
    apply hom_ext
    intro A g
    change C.comp (r.iso.inv.app A (Quotient.mk _ ⟨j,g⟩)) f = C.comp g (d.leg j)
    have h := r.iso.inv.naturality g (Quotient.mk (yonedaColimSetoid D _) ⟨j,C.id (D.obj j)⟩)
    change r.iso.inv.app A (Quotient.mk _ ⟨j,C.comp g (C.id _)⟩) = C.comp g (t j) at h
    erw [C.comp_id] at h
    erw [h, C.comp_assoc, hf j]
  have h := congrArg (fun v : PShHom _ _ =>
    v.app r.rep (r.iso.hom.app r.rep (C.id r.rep))) hFactor
  change C.comp (r.iso.inv.app _ (r.iso.hom.app _ (C.id r.rep))) f = fac d at h
  erw [iso_left, C.id_comp] at h
  exact h


def selfColimit {J C : SmallCat} (D : Functor J C)
    (hs : HasSplitIdempotents C) (h : HasSelfCocone J) : ColimitCocone D := by
  let j := h.1
  let t := h.2
  let e := D.map (t.leg j)
  have he : C.comp e e = e := by
    change C.comp (D.map (t.leg j)) (D.map (t.leg j)) = D.map (t.leg j)
    erw [← D.map_comp]
    exact congrArg D.map (t.comm (t.leg j))
  let s := hs e he
  let c : Cocone D s.target :=
    { leg := fun k => C.comp (D.map (t.leg k)) s.retract
      comm := by
        intro k l u
        erw [← C.comp_assoc, ← D.map_comp]
        exact congrArg (fun f => C.comp (D.map f) s.retract) (t.comm u) }
  refine ⟨s.target,c, {factor := fun d => C.comp s.section_ (d.leg j), factor_comm := ?_, uniq := ?_ }⟩
  · intro B d k
    change C.comp (C.comp (D.map (t.leg k)) s.retract) (C.comp s.section_ (d.leg j)) = d.leg k
    erw [C.comp_assoc, ← C.comp_assoc s.retract, s.retr_sect, ← C.comp_assoc, ← D.map_comp]
    exact congrArg (fun f => C.comp (D.map f) (d.leg j)) (t.comm (t.leg k)) |>.trans (d.comm (t.leg k))
  · intro B d f hf
    have hh : C.comp s.section_ (c.leg j) = C.id s.target := by
      change C.comp s.section_ (C.comp e s.retract) = _
      erw [splitAbsorb s, s.sect_retr]
    calc
      f = C.comp (C.id s.target) f := (C.id_comp f).symm
      _ = C.comp (C.comp s.section_ (c.leg j)) f := congrArg (fun g => C.comp g f) hh.symm
      _ = C.comp s.section_ (C.comp (c.leg j) f) := C.comp_assoc _ _ _
      _ = C.comp s.section_ (d.leg j) := congrArg (C.comp s.section_) (hf j)

theorem nonSplitNoSplit (h : HasSplitIdempotents nonSplitCat) : False := by
  let s := h (A := ()) Mon2.idem rfl
  have h₁ := s.sect_retr
  have h₂ := s.retr_sect
  change mon2Mul s.section_ s.retract = Mon2.one at h₁
  change mon2Mul s.retract s.section_ = Mon2.idem at h₂
  have comm (a b : Mon2) : mon2Mul a b = mon2Mul b a := by
    cases a <;> cases b <;> rfl
  exact Mon2.noConfusion (h₁.symm.trans ((comm _ _).trans h₂))

private theorem chainLeg {B : nonSplitCat.Obj} (c : Cocone nonSplitChain B) (n : Nat) :
    c.leg n = Mon2.idem := by
  have h := c.comm (show natCat.Hom n (n+1) from ⟨Nat.le_succ n⟩)
  change mon2Mul (if Nat.beq n (n+1) then Mon2.one else Mon2.idem) (c.leg (n+1)) = c.leg n at h
  have hb : Nat.beq n (n+1) = false := by
    cases ht : Nat.beq n (n+1)
    · rfl
    · exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self n) (Nat.eq_of_beq_eq_true ht))
  rw [hb] at h
  change mon2Mul Mon2.idem (c.leg (n+1)) = c.leg n at h
  have hh (f : Mon2) : mon2Mul Mon2.idem f = Mon2.idem := by cases f <;> rfl
  exact h.symm.trans (hh _)

theorem nonSplitNoColimit (c : ColimitCocone nonSplitChain) : False := by
  have h₁ := c.isColimit.uniq c.cocone Mon2.one (by
    intro j
    change mon2Mul (c.cocone.leg j) Mon2.one = _
    erw [chainLeg c.cocone j] <;> rfl)
  have h₂ := c.isColimit.uniq c.cocone Mon2.idem (by
    intro j
    change mon2Mul (c.cocone.leg j) Mon2.idem = _
    erw [chainLeg c.cocone j] <;> rfl)
  exact Mon2.noConfusion (h₁.trans h₂.symm)

def splitHasSplit : HasSplitIdempotents splitIdemCat := by
  intro A e he
  cases A with
  | unitObj =>
    change Mon2 at e
    cases e with
    | one => exact ⟨SplitObj.unitObj, Mon2.one, Mon2.one, rfl, rfl⟩
    | idem => exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩
  | idemObj =>
    change Unit at e
    cases e
    exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩

def splitChainCocone : Cocone splitChain SplitObj.idemObj where
  leg := fun _ => ()
  comm := fun _ => rfl

private theorem splitChainLeg (c : Cocone splitChain SplitObj.unitObj) (n : Nat) :
    c.leg n = Mon2.idem := by
  have h := c.comm (show natCat.Hom n (n+1) from ⟨Nat.le_succ n⟩)
  change mon2Mul (if Nat.beq n (n+1) then Mon2.one else Mon2.idem) (c.leg (n+1)) = c.leg n at h
  have hb : Nat.beq n (n+1) = false := by
    cases ht : Nat.beq n (n+1)
    · rfl
    · exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self n) (Nat.eq_of_beq_eq_true ht))
  rw [hb] at h
  change mon2Mul Mon2.idem (c.leg (n+1)) = c.leg n at h
  have hh (f : Mon2) : mon2Mul Mon2.idem f = Mon2.idem := by cases f <;> rfl
  exact h.symm.trans (hh _)

def splitChainColimit : ColimitCocone splitChain := by
  let fac : {B : splitIdemCat.Obj} → Cocone splitChain B → splitIdemCat.Hom SplitObj.idemObj B
    | .unitObj, _ => ()
    | .idemObj, _ => ()
  refine ⟨SplitObj.idemObj, splitChainCocone, {factor := @fac, factor_comm := ?_, uniq := ?_}⟩
  · intro B d n
    cases B with
    | unitObj => exact (splitChainLeg d n).symm
    | idemObj => rfl
  · intro B d f hf
    cases B <;> cases f <;> rfl

end OMA.Aux_mo_512002

open OMA.S_mo_512002 OMA.Aux_mo_512002 in
theorem OMA.solution : type_of% @OMA.S_mo_512002.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J C D
    exact ⟨pshUniversal D⟩
  · intro K C ⟨hp⟩ J ⟨hj⟩ D
    exact ⟨transferFiltered hp hj D⟩
  · intro J C D ⟨hs⟩ ⟨hc⟩
    let r := representSelf (yonedaColim D) hs hc
    exact ⟨⟨r⟩,⟨representColimit D r⟩⟩
  · intro K C ⟨hs⟩ ⟨hp⟩ ⟨hb⟩ ⟨ha⟩
    exact ⟨{ hasColimit := fun hj D =>
                representColimit D (representSelf (yonedaColim D) hs (hb hj D (transferFiltered hp hj D)))
             presentable := ha }⟩
  · exact nonSplitNoSplit
  · exact nonSplitNoColimit
  · exact ⟨splitHasSplit⟩
  · exact ⟨splitChainColimit⟩
  · intro J ⟨hj⟩ ⟨hf⟩ D
    exact ⟨selfColimit D splitHasSplit (hf hj (idFunctor J))⟩
