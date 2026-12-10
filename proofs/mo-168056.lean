import OMAStatements.S_mo_168056
import Mathlib

-- Problem: mo-168056
-- Upstream: https://mathoverflow.net/questions/168056
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_168056

open OMA.S_mo_168056

local instance modGroup {S : OMA.S_mo_168056.Ring} (M : SMod S) : AddCommGroup M.Carrier := by
  letI : Add M.Carrier := ⟨M.add⟩
  letI : Zero M.Carrier := ⟨M.zero⟩
  letI : Neg M.Carrier := ⟨M.neg⟩
  exact { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with
    add_comm := M.add_comm }

local instance bimGroup {A : OMA.S_mo_168056.Ring} (M : Bimod A) : AddCommGroup M.Carrier := by
  letI : Add M.Carrier := ⟨M.add⟩
  letI : Zero M.Carrier := ⟨M.zero⟩
  letI : Neg M.Carrier := ⟨M.neg⟩
  exact { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with
    add_comm := M.add_comm }

variable {S : OMA.S_mo_168056.Ring} {L M N : SMod S}

def addHom (f : SModHom M N) : M.Carrier →+ N.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem hom_zero (f : SModHom M N) : f.toFun M.zero = N.zero :=
  (addHom f).map_zero

theorem hom_neg (f : SModHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) :=
  (addHom f).map_neg x

theorem hom_sub (f : SModHom M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) :=
  (addHom f).map_sub x y

def actHom (s : S.Carrier) : M.Carrier →+ M.Carrier :=
  AddMonoidHom.mk' (M.act s) (M.act_add s)

theorem act_zero' (s : S.Carrier) : M.act s M.zero = M.zero :=
  (actHom (M := M) s).map_zero

theorem act_sub' (s : S.Carrier) (x y : M.Carrier) :
    M.act s (M.sub x y) = M.sub (M.act s x) (M.act s y) :=
  (actHom (M := M) s).map_sub x y

def subHom (f g : SModHom M N) : SModHom M N where
  toFun x := N.sub (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add]
    change (f.toFun x + f.toFun y) - (g.toFun x + g.toFun y) =
      (f.toFun x - g.toFun x) + (f.toFun y - g.toFun y)
    abel
  map_act s x := by
    rw [f.map_act, g.map_act, act_sub']

def kerMod (q : SModHom M N) : SMod S where
  Carrier := {x : M.Carrier // q.toFun x = N.zero}
  zero := ⟨M.zero, hom_zero q⟩
  add x y := ⟨M.add x.1 y.1, by rw [q.map_add, x.2, y.2, N.zero_add]⟩
  neg x := ⟨M.neg x.1, by rw [hom_neg, x.2]; exact neg_zero⟩
  act s x := ⟨M.act s x.1, by rw [q.map_act, x.2, act_zero']⟩
  add_assoc _ _ _ := Subtype.ext (M.add_assoc _ _ _)
  zero_add _ := Subtype.ext (M.zero_add _)
  add_zero _ := Subtype.ext (M.add_zero _)
  add_left_neg _ := Subtype.ext (M.add_left_neg _)
  add_comm _ _ := Subtype.ext (M.add_comm _ _)
  act_add _ _ _ := Subtype.ext (M.act_add _ _ _)
  add_act _ _ _ := Subtype.ext (M.add_act _ _ _)
  mul_act _ _ _ := Subtype.ext (M.mul_act _ _ _)
  one_act _ := Subtype.ext (M.one_act _)

def intoKer (q : SModHom M N) (f : SModHom L M)
    (h : ∀ x, q.toFun (f.toFun x) = N.zero) : SModHom L (kerMod q) where
  toFun x := ⟨f.toFun x, h x⟩
  map_add _ _ := Subtype.ext (f.map_add _ _)
  map_act _ _ := Subtype.ext (f.map_act _ _)

def liftKer (P : ProjResolution N) (n : Nat) {B C D : SMod S}
    (p : SModHom B C) (q : SModHom C D)
    (hp : ∀ x, q.toFun (p.toFun x) = D.zero)
    (sec : ∀ x : C.Carrier, q.toFun x = D.zero → {y : B.Carrier // p.toFun y = x})
    (f : SModHom (P.obj n) C) (hf : ∀ x, q.toFun (f.toFun x) = D.zero) :
    {g : SModHom (P.obj n) B // ∀ x, p.toFun (g.toFun x) = f.toFun x} := by
  let u := P.proj n B (kerMod q) (intoKer q p hp)
    (fun x => (sec x.1 x.2).1)
    (fun x => Subtype.ext (sec x.1 x.2).2) (intoKer q f hf)
  exact ⟨u.1, fun x => congrArg Subtype.val (u.2 x)⟩


def cmpZero (P Q : ProjResolution N) :=
  P.proj 0 (Q.obj 0) N Q.aug Q.aug_sec Q.aug_sec_eq P.aug

structure CmpPair (P Q : ProjResolution N) (n : Nat) where
  f : SModHom (P.obj n) (Q.obj n)
  g : SModHom (P.obj (n+1)) (Q.obj (n+1))
  comm : ∀ x, (Q.d n).toFun (g.toFun x) = f.toFun ((P.d n).toFun x)

def cmpPair (P Q : ProjResolution N) : (n : Nat) → CmpPair P Q n
  | 0 => by
    let f := cmpZero P Q
    let g := liftKer P 1 (Q.d 0) Q.aug Q.aug_d0 Q.d0_sec
      (SModHom.comp f.1 (P.d 0)) (fun x => by
        change Q.aug.toFun (f.1.toFun ((P.d 0).toFun x)) = N.zero
        rw [f.2, P.aug_d0])
    exact ⟨f.1, g.1, g.2⟩
  | n + 1 => by
    let prev := cmpPair P Q n
    let g := liftKer P (n+2) (Q.d (n+1)) (Q.d n) (Q.d_comp n) (Q.d_sec n)
      (SModHom.comp prev.g (P.d (n+1))) (fun x => by
        change (Q.d n).toFun (prev.g.toFun ((P.d (n+1)).toFun x)) = (Q.obj n).zero
        rw [prev.comm, P.d_comp, hom_zero])
    exact ⟨prev.g, g.1, g.2⟩

def compare (P Q : ProjResolution N) : ChainMap P Q where
  f n := (cmpPair P Q n).f
  comm_aug := (cmpZero P Q).2
  comm_d n := (cmpPair P Q n).comm

def htZero {P Q : ProjResolution N} (f g : ChainMap P Q) :=
  liftKer P 0 (Q.d 0) Q.aug Q.aug_d0 Q.d0_sec (subHom (f.f 0) (g.f 0))
    (fun x => by
      change Q.aug.toFun ((Q.obj 0).sub ((f.f 0).toFun x) ((g.f 0).toFun x)) = N.zero
      rw [hom_sub, f.comm_aug, g.comm_aug]
      exact sub_self _)

structure HtPair {P Q : ProjResolution N} (f g : ChainMap P Q) (n : Nat) where
  s : SModHom (P.obj n) (Q.obj (n+1))
  t : SModHom (P.obj (n+1)) (Q.obj (n+2))
  comm : ∀ x, (Q.d (n+1)).toFun (t.toFun x) =
    (Q.obj (n+1)).sub ((Q.obj (n+1)).sub ((f.f (n+1)).toFun x) ((g.f (n+1)).toFun x))
      (s.toFun ((P.d n).toFun x))

def htPair {P Q : ProjResolution N} (f g : ChainMap P Q) : (n : Nat) → HtPair f g n
  | 0 => by
    let prev := htZero f g
    let t := liftKer P 1 (Q.d 1) (Q.d 0) (Q.d_comp 0) (Q.d_sec 0)
      (subHom (subHom (f.f 1) (g.f 1)) (SModHom.comp prev.1 (P.d 0))) (fun x => by
        change (Q.d 0).toFun ((Q.obj 1).sub ((Q.obj 1).sub ((f.f 1).toFun x)
          ((g.f 1).toFun x)) (prev.1.toFun ((P.d 0).toFun x))) = (Q.obj 0).zero
        rw [hom_sub, hom_sub, f.comm_d, g.comm_d, prev.2]
        exact sub_self _)
    exact ⟨prev.1, t.1, t.2⟩
  | n+1 => by
    let prev := htPair f g n
    let t := liftKer P (n+2) (Q.d (n+2)) (Q.d (n+1)) (Q.d_comp (n+1)) (Q.d_sec (n+1))
      (subHom (subHom (f.f (n+2)) (g.f (n+2))) (SModHom.comp prev.t (P.d (n+1)))) (fun x => by
        change (Q.d (n+1)).toFun ((Q.obj (n+2)).sub ((Q.obj (n+2)).sub ((f.f (n+2)).toFun x)
          ((g.f (n+2)).toFun x)) (prev.t.toFun ((P.d (n+1)).toFun x))) = (Q.obj (n+1)).zero
        rw [hom_sub, hom_sub, f.comm_d, g.comm_d, prev.comm, P.d_comp, hom_zero]
        change _ - (_ - 0) = (0 : (Q.obj (n+1)).Carrier)
        simp)
    exact ⟨prev.t, t.1, t.2⟩

def homotopy {P Q : ProjResolution N} (f g : ChainMap P Q) : ChainHomotopy f g where
  s n := (htPair f g n).s
  htpy_zero x := ((htZero f g).2 x).symm
  htpy_succ n x := by
    have h := (htPair f g n).comm x
    change _ = (Q.obj (n+1)).add ((Q.d (n+1)).toFun ((htPair f g n).t.toFun x))
      ((htPair f g n).s.toFun ((P.d n).toFun x))
    rw [h]
    exact (sub_add_cancel _ _).symm


theorem induced_htpy {P Q : ProjResolution N} {f g : ChainMap P Q}
    (h : ChainHomotopy f g) (M : SMod S) (n : Nat) (q : ResExt Q M n) :
    inducedExtMap f M n q = inducedExtMap g M n q := by
  induction q using Quot.inductionOn with
  | _ phi =>
    apply Quot.sound
    cases n with
    | zero =>
      intro x
      change phi.1.toFun ((f.f 0).toFun x) = phi.1.toFun ((g.f 0).toFun x)
      have hh := congrArg phi.1.toFun (h.htpy_zero x)
      rw [hom_sub, phi.2] at hh
      exact sub_eq_zero.mp hh
    | succ n =>
      refine ⟨SModHom.comp phi.1 (h.s n), fun x => ?_⟩
      change M.sub (phi.1.toFun ((f.f (n+1)).toFun x))
        (phi.1.toFun ((g.f (n+1)).toFun x)) = phi.1.toFun ((h.s n).toFun ((P.d n).toFun x))
      rw [← hom_sub, h.htpy_succ, phi.1.map_add, phi.2, M.zero_add]

theorem induced_comp {P Q R : ProjResolution N} (f : ChainMap P Q) (g : ChainMap Q R)
    (M : SMod S) (n : Nat) (q : ResExt R M n) :
    inducedExtMap f M n (inducedExtMap g M n q) = inducedExtMap (ChainMap.comp g f) M n q := by
  induction q using Quot.inductionOn with
  | _ phi => rfl

theorem induced_id (P : ProjResolution N) (M : SMod S) (n : Nat) (q : ResExt P M n) :
    inducedExtMap (ChainMap.id P) M n q = q := by
  induction q using Quot.inductionOn with
  | _ phi =>
    obtain ⟨⟨f, ha, hs⟩, hc⟩ := phi
    rfl

def extEquiv (P Q : ProjResolution N) (M : SMod S) (n : Nat) :
    ResExt Q M n ≃ ResExt P M n where
  toFun := inducedExtMap (compare P Q) M n
  invFun := inducedExtMap (compare Q P) M n
  left_inv q := by
    rw [induced_comp, induced_htpy (homotopy _ (ChainMap.id Q)), induced_id]
  right_inv p := by
    rw [induced_comp, induced_htpy (homotopy _ (ChainMap.id P)), induced_id]

section Hoch

variable {A : OMA.S_mo_168056.Ring} (M : Bimod A)

def invToHH0 (m : BimodInvariants M) : HochCocycle0 M :=
  ⟨m.1, fun a => by
    change M.sub (M.lact a m.1) (M.ract m.1 a) = M.zero
    rw [m.2]
    exact sub_self _⟩

def hh0Equiv : HochCocycle0 M ≃ BimodInvariants M where
  toFun := hh0ToInv M
  invFun := invToHH0 M
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

def lactHom (a : A.Carrier) : M.Carrier →+ M.Carrier :=
  AddMonoidHom.mk' (M.lact a) (M.lact_add a)

def ractHom (b : A.Carrier) : M.Carrier →+ M.Carrier :=
  AddMonoidHom.mk' (fun x => M.ract x b) (fun x y => M.ract_add x y b)

theorem d0_leibniz (m : M.Carrier) (a b : A.Carrier) :
    (hochD0 M m).toFun (A.mul a b) =
      M.add (M.lact a ((hochD0 M m).toFun b)) (M.ract ((hochD0 M m).toFun a) b) := by
  change M.sub (M.lact (A.mul a b) m) (M.ract m (A.mul a b)) =
    M.add (M.lact a (M.sub (M.lact b m) (M.ract m b))) (M.ract (M.sub (M.lact a m) (M.ract m a)) b)
  rw [M.mul_lact, M.mul_ract]
  have hl := (lactHom M a).map_sub (M.lact b m) (M.ract m b)
  have hr := (ractHom M b).map_sub (M.lact a m) (M.ract m a)
  change M.lact a (M.sub (M.lact b m) (M.ract m b)) =
    M.sub (M.lact a (M.lact b m)) (M.lact a (M.ract m b)) at hl
  change M.ract (M.sub (M.lact a m) (M.ract m a)) b =
    M.sub (M.ract (M.lact a m) b) (M.ract (M.ract m a) b) at hr
  rw [hl, hr, M.bimod_assoc]
  change M.lact a (M.lact b m) - M.ract (M.ract m a) b =
    M.lact a (M.lact b m) - M.lact a (M.ract m b) +
      (M.lact a (M.ract m b) - M.ract (M.ract m a) b)
  abel

theorem d_squared (m : M.Carrier) (a b : A.Carrier) :
    hochD1 M (hochD0 M m) a b = M.zero := by
  let d : Derivation M := ⟨hochD0 M m, d0_leibniz M m⟩
  exact (derToCocycle1 M d).2 a b

def cocycleToDer (f : HochCocycle1 M) : Derivation M where
  toHochCochain1 := f.1
  leibniz a b := by
    have h := f.2 a b
    change M.lact a (f.1.toFun b) - f.1.toFun (A.mul a b) +
      M.ract (f.1.toFun a) b = (0 : M.Carrier) at h
    change f.1.toFun (A.mul a b) = M.lact a (f.1.toFun b) + M.ract (f.1.toFun a) b
    have h' := congrArg (fun z => z + f.1.toFun (A.mul a b)) h
    simpa only [sub_add_eq_add_sub, add_sub_cancel_right, zero_add] using h'.symm

def hh1ToOutDer : HH1 M → OutDer M :=
  Quot.lift (fun f => Quot.mk _ (cocycleToDer M f)) (fun _ _ h => Quot.sound h)

def hh1Equiv : OutDer M ≃ HH1 M where
  toFun := outDerToHH1 M
  invFun := hh1ToOutDer M
  left_inv q := by
    induction q using Quot.inductionOn with
    | _ d => cases d; rfl
  right_inv q := by
    induction q using Quot.inductionOn with
    | _ f => cases f; rfl

end Hoch

theorem positiveWitness :
    outDerToHH1 dualNumBimod (Quot.mk _ epsDer) ≠ outDerToHH1 dualNumBimod (Quot.mk _ zeroEpsDer) := by
  let eval : HH1 dualNumBimod → Int :=
    Quot.lift (fun f => (f.1.toFun (0, 1)).2) (fun f g h => by
      obtain ⟨m, hm⟩ := h
      have hh := congrArg Prod.snd (hm (0, 1))
      change (f.1.toFun (0, 1)).2 + -(g.1.toFun (0, 1)).2 =
        0 * m.2 + 1 * m.1 + -(m.1 * 1 + m.2 * 0) at hh
      omega)
  intro h
  have hh := congrArg eval h
  change (1 : Int) = 0 at hh
  omega

theorem negativeWitness :
    ¬ ∃ s : dualNumBimod.Carrier → dualNumEnvBimod.Carrier,
          (∀ a x, s (dualNumBimod.lact a x) = dualNumEnvBimod.lact a (s x)) ∧
          (∀ x b, s (dualNumBimod.ract x b) = dualNumEnvBimod.ract (s x) b) ∧
          (∀ x, dualNumMult (s x) = x) := by
  rintro ⟨s, hl, hr, hs⟩
  have h := (hl (0, 1) (1, 0)).symm.trans (hr (1, 0) (0, 1))
  have h1 := congrArg (fun x : (Int × Int) × (Int × Int) => x.1.2) h
  change 0 * (s (1, 0)).1.2 = (s (1, 0)).1.1 * 1 + (s (1, 0)).1.2 * 0 at h1
  have h2 := congrArg Prod.fst (hs (1, 0))
  change (s (1, 0)).1.1 = 1 at h2
  omega

end OMA.Aux_mo_168056

open OMA.S_mo_168056 OMA.Aux_mo_168056 in
theorem OMA.solution : type_of% @OMA.S_mo_168056.main := by
  refine ⟨?_, ?_, ?_, positiveWitness, negativeWitness⟩
  · intro S N P Q
    exact ⟨compare P Q, compare Q P, ⟨homotopy _ _⟩, ⟨homotopy _ _⟩⟩
  · intro S N P Q M
    exact ⟨compare P Q, fun n => ⟨extEquiv P Q M n, fun _ => rfl⟩⟩
  · intro A M
    exact ⟨d_squared M, ⟨hh0Equiv M, fun _ => rfl⟩, ⟨hh1Equiv M, fun _ => rfl⟩⟩
