import OMAStatements.S_mo_485264
import Mathlib

-- Problem: mo-485264
-- Upstream: https://mathoverflow.net/questions/485264
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_485264
open OMA.S_mo_485264
noncomputable section
section
variable {H G : GroupData} {φ : GroupHomData H G}
  {A : PrincipalBundle H} {D : PrincipalBundle G}
  (j : EquivMap φ A.toRightGSet D.toRightGSet)

theorem compat (x : InducedCarrier φ A.toRightGSet) :
    baseMap j (inducedToBase φ _ x) = proj _ (inducedToTotal j x) := by
  induction x using Quot.ind with
  | _ p => exact Quot.sound (r := OrbitRel D.toRightGSet) ⟨p.2, rfl⟩

theorem uniquePoint (x y : InducedCarrier φ A.toRightGSet)
    (b : inducedToBase φ _ x = inducedToBase φ _ y)
    (t : inducedToTotal j x = inducedToTotal j y) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      let h := A.trans p.1 q.1 b
      have e : A.act p.1 h = q.1 := A.act_trans _ _ _
      apply Quot.sound
      refine ⟨h, e, D.act_free (j.toFun p.1) _ _ ?_⟩
      change D.act (j.toFun p.1) p.2 = D.act (j.toFun q.1) q.2 at t
      rw [t, ← D.act_mul, ← j.map_act, e]

theorem existsPoint (b : BaseSpace A.toRightGSet) (t : D.Carrier)
    (c : baseMap j b = proj _ t) :
    ∃ x : InducedCarrier φ A.toRightGSet, inducedToBase φ _ x = b ∧ inducedToTotal j x = t := by
  induction b using Quot.ind with
  | _ a =>
    exact ⟨Quot.mk _ (a, D.trans (j.toFun a) t c), rfl, D.act_trans _ _ _⟩

theorem totalAct (x : InducedCarrier φ A.toRightGSet) (g : G.Carrier) :
    inducedToTotal j (inducedAct φ _ x g) = D.act (inducedToTotal j x) g := by
  induction x using Quot.ind with
  | _ p => exact (D.act_mul _ _ _).symm

theorem baseAct (x : InducedCarrier φ A.toRightGSet) (g : G.Carrier) :
    inducedToBase φ _ (inducedAct φ _ x g) = inducedToBase φ _ x := by
  induction x using Quot.ind
  rfl

def forward : EquivMap (idHom G) (InducedRightGSet φ A.toRightGSet) (PullbackRightGSet j) where
  toFun x := ⟨_, _, compat j x⟩
  map_act x g := by
    change PullbackCarrier.mk _ _ (compat j (inducedAct φ _ x g)) =
      PullbackCarrier.mk (inducedToBase φ _ x) (D.act (inducedToTotal j x) g) _
    congr 1
    · exact baseAct x g
    · exact totalAct j x g

def back : EquivMap (idHom G) (PullbackRightGSet j) (InducedRightGSet φ A.toRightGSet) where
  toFun y := (existsPoint j y.base y.total y.compat).choose
  map_act y g := by
    have u := (existsPoint j _ _ ((PullbackRightGSet j).act y g).compat).choose_spec
    have v := (existsPoint j _ _ y.compat).choose_spec
    apply uniquePoint j
    · rw [show (InducedRightGSet φ A.toRightGSet).act = inducedAct φ _ from rfl, baseAct]
      exact u.1.trans v.1.symm
    · rw [show (InducedRightGSet φ A.toRightGSet).act = inducedAct φ _ from rfl, totalAct]
      exact u.2.trans
        (congrArg (fun z => D.act z g) v.2.symm)

theorem backSpec (y : PullbackCarrier j) :
    inducedToBase φ _ ((back j).toFun y) = y.base ∧
    inducedToTotal j ((back j).toFun y) = y.total :=
  (existsPoint j _ _ y.compat).choose_spec

variable {P : PrincipalBundle G}
def descend (f : EquivMap (idHom G) P.toRightGSet (InducedRightGSet φ A.toRightGSet)) :
    BaseSpace P.toRightGSet → BaseSpace A.toRightGSet :=
  Quot.lift (fun p => inducedToBase φ _ (f.toFun p)) (by
    rintro a b ⟨g, rfl⟩
    rw [f.map_act]
    exact (baseAct _ _).symm)

def liftMap (f : EquivMap (idHom G) P.toRightGSet D.toRightGSet)
    (b : BaseSpace P.toRightGSet → BaseSpace A.toRightGSet)
    (c : ∀ m, baseMap j (b m) = baseMap f m) :
    EquivMap (idHom G) P.toRightGSet (InducedRightGSet φ A.toRightGSet) where
  toFun p := (back j).toFun ⟨_, _, c (proj _ p)⟩
  map_act p g := by
    refine Eq.trans ?_ ((back j).map_act ⟨_, _, c (proj _ p)⟩ g)
    apply congrArg (back j).toFun
    change PullbackCarrier.mk (b (proj _ (P.act p g))) (f.toFun (P.act p g)) _ =
      PullbackCarrier.mk (b (proj _ p)) (D.act (f.toFun p) g) _
    congr 1
    · exact congrArg b (Quot.sound (r := OrbitRel P.toRightGSet) ⟨g, rfl⟩).symm
    · exact f.map_act p g

theorem mapExt {X Y : RightGSet G} {f k : EquivMap (idHom G) X Y}
    (h : ∀ p, f.toFun p = k.toFun p) : f = k := by
  cases f
  cases k
  congr 1
  exact funext h
end

section
variable {K H G : GroupData} {ψ : GroupHomData K H} {φ : GroupHomData H G}
  {C : PrincipalBundle K} {A : PrincipalBundle H} {D P : PrincipalBundle G}
  {k : EquivMap ψ C.toRightGSet A.toRightGSet}
  {j : EquivMap φ A.toRightGSet D.toRightGSet}
  {f : EquivMap (idHom G) P.toRightGSet D.toRightGSet}

def composite (k : EquivMap ψ C.toRightGSet A.toRightGSet)
    (j : EquivMap φ A.toRightGSet D.toRightGSet) :
    EquivMap (compHom ψ φ) C.toRightGSet D.toRightGSet where
  toFun x := j.toFun (k.toFun x)
  map_act x g := by rw [k.map_act, j.map_act]; rfl

theorem transitionBase (x : InducedCarrier (compHom ψ φ) C.toRightGSet) :
    baseMap k (inducedToBase _ _ x) = inducedToBase φ _ (inducedTransition k x) := by
  induction x using Quot.ind
  rfl

theorem transitionTotal (x : InducedCarrier (compHom ψ φ) C.toRightGSet) :
    inducedToTotal j (inducedTransition k x) = inducedToTotal (composite k j) x := by
  induction x using Quot.ind
  rfl

def down (F : FrameLiftTriangle k j f) : BaseLiftTriangle k j f where
  tau1 := descend F.f1
  tau2 := descend F.f2
  comm1 := by
    intro m
    induction m using Quot.ind with
    | _ p => exact (compat j _).trans (congrArg (proj _) (F.comm1 p))
  comm2 := by
    intro m
    induction m using Quot.ind with
    | _ p =>
      exact (transitionBase (k := k) (F.f2.toFun p)).trans
        (congrArg (inducedToBase φ _) (F.comm2 p))

theorem second (B : BaseLiftTriangle k j f) (m : BaseSpace P.toRightGSet) :
    baseMap (composite k j) (B.tau2 m) = baseMap f m := by
  have e (b : BaseSpace C.toRightGSet) : baseMap (composite k j) b = baseMap j (baseMap k b) := by
    induction b using Quot.ind
    rfl
  rw [e, B.comm2, B.comm1]

def up (B : BaseLiftTriangle k j f) : FrameLiftTriangle k j f where
  f1 := liftMap j f B.tau1 B.comm1
  f2 := liftMap (composite k j) f B.tau2 (second B)
  comm1 p := (backSpec j ⟨_, _, B.comm1 (proj _ p)⟩).2
  comm2 p := by
    have a := backSpec j ⟨_, _, B.comm1 (proj _ p)⟩
    have b := backSpec (composite k j) ⟨_, _, second B (proj _ p)⟩
    apply uniquePoint j
    · refine (transitionBase (k := k) (φ := φ) ((liftMap (composite k j) f B.tau2 (second B)).toFun p)).symm.trans ?_
      exact (congrArg (baseMap k) b.1).trans ((B.comm2 _).trans a.1.symm)
    · refine (transitionTotal (k := k) (j := j) ((liftMap (composite k j) f B.tau2 (second B)).toFun p)).trans ?_
      exact b.2.trans a.2.symm

theorem baseExt {B B' : BaseLiftTriangle k j f}
    (a : ∀ p, B.tau1 (proj _ p) = B'.tau1 (proj _ p))
    (b : ∀ p, B.tau2 (proj _ p) = B'.tau2 (proj _ p)) : B = B' := by
  cases B
  cases B'
  congr 1
  · funext m
    induction m using Quot.ind with
    | _ p => exact a p
  · funext m
    induction m using Quot.ind with
    | _ p => exact b p

theorem downUp (B : BaseLiftTriangle k j f) : down (up B) = B := by
  apply baseExt
  · intro p
    exact (backSpec j ⟨_, _, B.comm1 (proj _ p)⟩).1
  · intro p
    exact (backSpec (composite k j) ⟨_, _, second B (proj _ p)⟩).1

theorem totalSecond (F : FrameLiftTriangle k j f) (p : P.Carrier) :
    inducedToTotal (composite k j) (F.f2.toFun p) = f.toFun p :=
  (transitionTotal (k := k) (j := j) (F.f2.toFun p)).symm.trans
    ((congrArg (inducedToTotal j) (F.comm2 p)).trans (F.comm1 p))

theorem injectDown {F F' : FrameLiftTriangle k j f} (e : down F = down F') : F = F' := by
  have a : F.f1 = F'.f1 := mapExt fun p => uniquePoint j _ _
    (congrArg (fun B => B.tau1 (proj _ p)) e) ((F.comm1 p).trans (F'.comm1 p).symm)
  have b : F.f2 = F'.f2 := mapExt fun p => uniquePoint (composite k j) _ _
    (congrArg (fun B => B.tau2 (proj _ p)) e) ((totalSecond F p).trans (totalSecond F' p).symm)
  cases F
  cases F'
  congr 1

theorem upDown (F : FrameLiftTriangle k j f) : up (down F) = F := injectDown (downUp _)

variable {I : IntervalData}
  {h : I.Carrier → EquivMap (idHom G) P.toRightGSet D.toRightGSet}
  {F0 : FrameLiftTriangle k j (h I.i0)} {F1 : FrameLiftTriangle k j (h I.i1)}
  {B0 : BaseLiftTriangle k j (h I.i0)} {B1 : BaseLiftTriangle k j (h I.i1)}

def fslice (F : FrameHomotopyTriangle I k j h F0 F1) (t : I.Carrier) :
    FrameLiftTriangle k j (h t) := ⟨F.L1 t, F.L2 t, F.comm1 t, F.comm2 t⟩

def bslice (B : BaseHomotopyTriangle I k j h B0 B1) (t : I.Carrier) :
    BaseLiftTriangle k j (h t) :=
  ⟨fun m => B.H1 m t, fun m => B.H2 m t, fun m => B.comm1 m t, fun m => B.comm2 m t⟩

theorem fend0 (F : FrameHomotopyTriangle I k j h F0 F1) : fslice F I.i0 = F0 := by
  have a : (fslice F I.i0).f1 = F0.f1 := F.end1_i0
  have b : (fslice F I.i0).f2 = F0.f2 := F.end2_i0
  generalize fslice F I.i0 = X at *
  cases X
  cases F0
  congr 1

theorem bend0 (B : BaseHomotopyTriangle I k j h B0 B1) : bslice B I.i0 = B0 :=
  baseExt (fun _ => B.end1_i0 _) (fun _ => B.end2_i0 _)

theorem fend1 (F : FrameHomotopyTriangle I k j h F0 F1) : fslice F I.i1 = F1 := by
  have a : (fslice F I.i1).f1 = F1.f1 := F.end1_i1
  have b : (fslice F I.i1).f2 = F1.f2 := F.end2_i1
  generalize fslice F I.i1 = X at *
  cases X
  cases F1
  congr 1

theorem bend1 (B : BaseHomotopyTriangle I k j h B0 B1) : bslice B I.i1 = B1 :=
  baseExt (fun _ => B.end1_i1 _) (fun _ => B.end2_i1 _)

variable (e0 : down F0 = B0) (e1 : down F1 = B1)

def downH (X : FrameHomotopyTriangle I k j h F0 F1) :
    BaseHomotopyTriangle I k j h B0 B1 := by
  let Y := fun t => down (fslice X t)
  have r0 : Y I.i0 = B0 := (congrArg down (fend0 X)).trans e0
  have r1 : Y I.i1 = B1 := (congrArg down (fend1 X)).trans e1
  exact ⟨fun m t => (Y t).tau1 m, fun m t => (Y t).tau2 m,
    fun m t => (Y t).comm1 m, fun m t => (Y t).comm2 m,
    fun m => congrArg (fun Z => Z.tau1 m) r0,
    fun m => congrArg (fun Z => Z.tau1 m) r1,
    fun m => congrArg (fun Z => Z.tau2 m) r0,
    fun m => congrArg (fun Z => Z.tau2 m) r1⟩

def upH (X : BaseHomotopyTriangle I k j h B0 B1) :
    FrameHomotopyTriangle I k j h F0 F1 := by
  let Y := fun t => up (bslice X t)
  have r0 : Y I.i0 = F0 := (congrArg up (bend0 X)).trans ((congrArg up e0.symm).trans (upDown _))
  have r1 : Y I.i1 = F1 := (congrArg up (bend1 X)).trans ((congrArg up e1.symm).trans (upDown _))
  exact ⟨fun t => (Y t).f1, fun t => (Y t).f2,
    fun t => (Y t).comm1, fun t => (Y t).comm2,
    congrArg (fun Z => Z.f1) r0,
    congrArg (fun Z => Z.f1) r1,
    congrArg (fun Z => Z.f2) r0,
    congrArg (fun Z => Z.f2) r1⟩

theorem fext {X Y : FrameHomotopyTriangle I k j h F0 F1}
    (e : ∀ t, fslice X t = fslice Y t) : X = Y := by
  have a : X.L1 = Y.L1 := funext fun t => congrArg (fun Z => Z.f1) (e t)
  have b : X.L2 = Y.L2 := funext fun t => congrArg (fun Z => Z.f2) (e t)
  cases X
  cases Y
  congr 1

theorem bext {X Y : BaseHomotopyTriangle I k j h B0 B1}
    (e : ∀ t, bslice X t = bslice Y t) : X = Y := by
  have a : X.H1 = Y.H1 := funext fun m => funext fun t => congrArg (fun Z => Z.tau1 m) (e t)
  have b : X.H2 = Y.H2 := funext fun m => funext fun t => congrArg (fun Z => Z.tau2 m) (e t)
  cases X
  cases Y
  congr 1
end

def two : GroupData where
  Carrier := Bool
  mul := Bool.xor
  one := false
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def pairSet : RightGSet two where
  Carrier := Bool × Bool
  act x g := (x.1, Bool.xor x.2 g)
  act_one := by rintro ⟨a,b⟩; cases b <;> rfl
  act_mul := by
    rintro ⟨a,b⟩ g h
    change (a, (b ^^ g) ^^ h) = (a, b ^^ (g ^^ h))
    cases b <;> cases g <;> cases h <;> rfl

def tag : BaseSpace pairSet → Bool :=
  Quot.lift Prod.fst (by
    rintro a b ⟨g, rfl⟩
    rfl)

def pairBundle : PrincipalBundle two where
  toRightGSet := pairSet
  act_free := by
    rintro ⟨a,b⟩ g h e
    have d : (b ^^ g) = (b ^^ h) := congrArg Prod.snd e
    cases b <;> cases g <;> cases h <;> first | rfl | contradiction
  trans x y _ := x.2 ^^ y.2
  act_trans := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have z : a = c := congrArg tag e
    subst c
    cases b <;> cases d <;> rfl

def forgetTag : EquivMap (idHom two) pairBundle.toRightGSet pairBundle.toRightGSet where
  toFun x := (false, x.2)
  map_act _ _ := rfl
end
end OMA.Aux_mo_485264

open OMA.S_mo_485264 OMA.Aux_mo_485264

theorem OMA.solution : type_of% @OMA.S_mo_485264.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H G φ A D j
    refine ⟨?_, forward j, back j, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
    · intro x g h e
      apply D.act_free (inducedToTotal j x)
      rw [← totalAct, ← totalAct, e]
    · intro x
      exact uniquePoint j _ _ (backSpec j ((forward j).toFun x)).1
        (backSpec j ((forward j).toFun x)).2
    · intro y
      have a := backSpec j y
      change PullbackCarrier.mk _ _ (compat j ((back j).toFun y)) = y
      cases y
      congr 1
      · exact a.1
      · exact a.2
  · intro K H G ψ φ C A D P k j f
    exact ⟨down, up, upDown, downUp, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro K H G ψ φ C A D P I k j h F0 F1 B0 B1 a b c d
    have e : down F0 = B0 := (baseExt a b).symm
    have z : down F1 = B1 := (baseExt c d).symm
    refine ⟨downH e z, upH e z, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · exact fun X => fext fun t => upDown (fslice X t)
    · exact fun X => bext fun t => downUp (bslice X t)
  · refine ⟨two, two, idHom two, pairBundle, pairBundle, pairBundle, forgetTag, forgetTag,
      fun p => Quot.mk _ ((p.2, p.2), false), ⟨true, by change true ≠ false; decide⟩, ?_, ?_⟩
    · rintro ⟨a,b⟩
      cases b <;> rfl
    · rintro ⟨τ, e⟩
      have q : proj pairSet (false, false) = proj pairSet (false, true) :=
        Quot.sound (r := OrbitRel pairSet) ⟨true, rfl⟩
      have bad : false = true := congrArg tag
        ((e (false, false)).symm.trans ((congrArg τ q).trans (e (false, true))))
      contradiction
