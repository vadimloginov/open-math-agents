import OMAStatements.S_mo_299070
import Mathlib

-- Problem: mo-299070
-- Upstream: https://mathoverflow.net/questions/299070
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_299070
open OMA.S_mo_299070
variable {A B : AbGroup} {K : FirstQuadBicomplex}

lemma cancel {a b c : A.carrier} (h : A.add a b = A.add a c) : b = c := by
  have t := congrArg (A.add (A.neg a)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at t

lemma idem {a : A.carrier} (h : a = A.add a a) : a = A.zero :=
  cancel (h.symm.trans (A.add_zero a).symm)

lemma mz (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply idem
  rw [← f.map_add, A.zero_add]

lemma rn (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

lemma mn (f : AbHom A B) (a : A.carrier) : f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply cancel (a := f.toFun a)
  rw [← f.map_add, rn, mz, rn]

lemma nz (A : AbGroup) : A.neg A.zero = A.zero := by
  simpa only [A.add_zero] using A.add_left_neg A.zero

lemma rev {x y a : A.carrier} (h : y = A.add x a) : x = A.add y (A.neg a) := by
  rw [h, A.add_assoc, rn, A.add_zero]

lemma eff {T : Type} {r : T → T → Prop} {x y : T}
    (h : Quot.mk r x = Quot.mk r y) (e : Equivalence r) : r x y :=
  @Quotient.exact T ⟨r, e⟩ x y h

lemma negsum (a b : A.carrier) :
    A.add (A.neg (A.neg a)) (A.neg b) = A.neg (A.add (A.neg a) b) := by
  apply cancel (a := A.add (A.neg a) b)
  rw [rn, A.add_assoc, A.add_comm b, A.add_assoc, A.add_left_neg, A.add_zero, rn]

lemma mix (a b c d : A.carrier) :
    A.add (A.neg (A.add a b)) (A.add c d) =
    A.add (A.add (A.neg a) c) (A.add (A.neg b) d) := by
  have e : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
    apply cancel (a := A.add a b)
    rw [rn, A.add_assoc, A.add_comm b, A.add_assoc, A.add_left_neg, A.add_zero, rn]
  rw [e, A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b),
    A.add_assoc, A.add_assoc]

lemma b1 {x y : Z1Tot K} (h : Quot.mk (B1TotRel K) x = Quot.mk _ y) :
    B1TotRel K x y := by
  apply eff h
  constructor
  · intro x
    refine ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · simp only [mz, AbGroup.add_zero]
    · simp only [mz, AbGroup.add_zero]
  · rintro x y ⟨a0, ah0, ah1⟩
    refine ⟨(K.obj 0 0).neg a0, ?_, ?_⟩
    · rw [mn]
      exact rev ah0
    · rw [mn]
      exact rev ah1
  · rintro x y z ⟨a0, ah0, ah1⟩ ⟨b0, bh0, bh1⟩
    refine ⟨(K.obj 0 0).add a0 b0, ?_, ?_⟩
    · rw [bh0, ah0, AbHom.map_add, AbGroup.add_assoc]
    · rw [bh1, ah1, AbHom.map_add, AbGroup.add_assoc]

lemma b2 {x y : Z2Tot K} (h : Quot.mk (B2TotRel K) x = Quot.mk _ y) :
    B2TotRel K x y := by
  apply eff h
  constructor
  · intro x
    refine ⟨(K.obj 1 0).zero, (K.obj 0 1).zero, ?_, ?_, ?_⟩
    · simp only [mz, AbGroup.add_zero]
    · simp only [mz, nz, AbGroup.add_zero]
    · simp only [mz, AbGroup.add_zero]
  · rintro x y ⟨a0, a1, ah0, ah1, ah2⟩
    refine ⟨(K.obj 1 0).neg a0, (K.obj 0 1).neg a1, ?_, ?_, ?_⟩
    · rw [mn]
      exact rev ah0
    · rw [mn, mn, negsum]
      exact rev ah1
    · rw [mn]
      exact rev ah2
  · rintro x y z ⟨a0, a1, ah0, ah1, ah2⟩ ⟨b0, b1, bh0, bh1, bh2⟩
    refine ⟨(K.obj 1 0).add a0 b0, (K.obj 0 1).add a1 b1, ?_, ?_, ?_⟩
    · rw [bh0, ah0, AbHom.map_add, AbGroup.add_assoc]
    · rw [AbHom.map_add, AbHom.map_add, mix, bh1, ah1, AbGroup.add_assoc]
    · rw [bh2, ah2, AbHom.map_add, AbGroup.add_assoc]

lemma b01 {x y : Z_E2_01 K} (h : Quot.mk (B_E2_01Rel K) x = Quot.mk _ y) :
    B_E2_01Rel K x y := by
  apply eff h
  constructor
  · intro x
    refine ⟨(K.obj 0 0).zero, ?_⟩
    · simp only [mz, AbGroup.add_zero]
  · rintro x y ⟨a0, ah0⟩
    refine ⟨(K.obj 0 0).neg a0, ?_⟩
    · rw [mn]
      exact rev ah0
  · rintro x y z ⟨a0, ah0⟩ ⟨b0, bh0⟩
    refine ⟨(K.obj 0 0).add a0 b0, ?_⟩
    · rw [bh0, ah0, AbHom.map_add, AbGroup.add_assoc]

lemma b20 {x y : Z_E2_20 K} (h : Quot.mk (B_E2_20Rel K) x = Quot.mk _ y) :
    B_E2_20Rel K x y := by
  apply eff h
  constructor
  · intro x
    refine ⟨(K.obj 1 0).zero, ?_, ?_⟩
    · simp only [mz]
    · simp only [mz, AbGroup.add_zero]
  · rintro x y ⟨a0, ah0, ah1⟩
    refine ⟨(K.obj 1 0).neg a0, ?_, ?_⟩
    · rw [mn, ah0, nz]
    · rw [mn]
      exact rev ah1
  · rintro x y z ⟨a0, ah0, ah1⟩ ⟨b0, bh0, bh1⟩
    refine ⟨(K.obj 1 0).add a0 b0, ?_, ?_⟩
    · rw [AbHom.map_add, ah0, bh0, AbGroup.add_zero]
    · rw [bh1, ah1, AbHom.map_add, AbGroup.add_assoc]

lemma b10 {x y : Z_E2_10 K} (h : Quot.mk (B_E2_10Rel K) x = Quot.mk _ y) :
    B_E2_10Rel K x y := by
  apply eff h
  constructor
  · intro x
    refine ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · simp only [mz]
    · simp only [mz, AbGroup.add_zero]
  · rintro x y ⟨a0, ah0, ah1⟩
    refine ⟨(K.obj 0 0).neg a0, ?_, ?_⟩
    · rw [mn, ah0, nz]
    · rw [mn]
      exact rev ah1
  · rintro x y z ⟨a0, ah0, ah1⟩ ⟨b0, bh0, bh1⟩
    refine ⟨(K.obj 0 0).add a0 b0, ?_, ?_⟩
    · rw [AbHom.map_add, ah0, bh0, AbGroup.add_zero]
    · rw [bh1, ah1, AbHom.map_add, AbGroup.add_assoc]

lemma inj (x y : E2_10 K) (h : inf1 K x = inf1 K y) : x = y := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  obtain ⟨a, p, q⟩ := b1 h
  simp only [AbGroup.zero_add] at q
  exact Quot.sound ⟨a, q.symm, p⟩

lemma ia (x y : E2_10 K) :
    inf1 K (addE2_10 K x y) = addH1Tot K (inf1 K x) (inf1 K y) := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  apply Quot.sound
  exact ⟨(K.obj 0 0).zero, by simp only [mz, AbGroup.add_zero], by simp only [mz]⟩

lemma ea (x y : H1Tot K) :
    edge K (addH1Tot K x y) = addE2_01 K (edge K x) (edge K y) := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y => rfl

lemma dz {a b : A.carrier} (h : a = b) : A.add a (A.neg b) = A.zero := by
  rw [h, rn]

lemma restore (a b : A.carrier) : A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, A.add_left_neg, A.add_zero]

lemma fiber (x y : H1Tot K) (h : edge K x = edge K y) :
    ∃ t, addH1Tot K (inf1 K t) x = y := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  obtain ⟨a, ha⟩ := b01 h.symm
  change x.x01 = (K.obj 0 1).add y.x01 ((K.dv 0 0).toFun a) at ha
  let u := (K.obj 1 0).add y.x10 ((K.dh 0 0).toFun a)
  refine ⟨Quot.mk _ ⟨(K.obj 1 0).add u ((K.obj 1 0).neg x.x10), ?_, ?_⟩, ?_⟩
  · rw [AbHom.map_add, mn]
    apply dz
    unfold u
    rw [← x.cross_eq, ha, AbHom.map_add, AbHom.map_add, y.cross_eq, K.dh_dv]
  · unfold u
    rw [AbHom.map_add, AbHom.map_add, mn, K.dh_dh, y.dh10_eq, x.dh10_eq,
      nz, AbGroup.add_zero, AbGroup.add_zero]
  · symm
    apply Quot.sound
    exact ⟨a, restore u x.x10, by simpa only [AbGroup.zero_add] using ha⟩

lemma ker (x : H1Tot K) : edge K x = zeroE2_01 K ↔ ∃ y, inf1 K y = x := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := fiber (inf1 K (zeroE2_10 K)) x h.symm
    exact ⟨_, (ia t (zeroE2_10 K)).trans ht⟩
  · rintro ⟨y, rfl⟩
    induction y using Quot.ind with | _ y => rfl

lemma unique {z : E2_01 K} {w w' : E2_20 K}
    (h : d2Rel K z w) (g : d2Rel K z w') : w = w' := by
  obtain ⟨x, a, u, rfl, rfl, p, q⟩ := h
  obtain ⟨y, b, v, e, rfl, r, s⟩ := g
  obtain ⟨c, hc⟩ := b01 e
  apply Quot.sound
  refine ⟨(K.obj 1 0).add b ((K.obj 1 0).neg ((K.obj 1 0).add a ((K.dh 0 0).toFun c))), ?_, ?_⟩
  · rw [AbHom.map_add, mn]
    apply dz
    rw [r, hc, AbHom.map_add, AbHom.map_add, p, K.dh_dv]
  · rw [s, q, AbHom.map_add, mn, AbHom.map_add, K.dh_dh, AbGroup.add_zero,
      AbGroup.add_comm _ ((K.dh 1 0).toFun b), ← AbGroup.add_assoc, rn, AbGroup.zero_add]

lemma total (z : E2_01 K) :
    ∃ w, d2Rel K z w ∧ ∀ w', d2Rel K z w' → w' = w := by
  induction z using Quot.ind with | _ x =>
  obtain ⟨a, h⟩ := x.dh_in_im_dv
  let y : Z_E2_20 K := ⟨(K.dh 1 0).toFun a, by
    rw [← K.dh_dv, h, K.dh_dh], K.dh_dh 1 0 a⟩
  have t : d2Rel K (Quot.mk _ x) (Quot.mk _ y) := ⟨x,a,y,rfl,rfl,h,rfl⟩
  exact ⟨_, t, fun _ g => unique g t⟩

lemma da (z z' : E2_01 K) (w w' : E2_20 K)
    (h : d2Rel K z w) (g : d2Rel K z' w') :
    d2Rel K (addE2_01 K z z') (addE2_20 K w w') := by
  obtain ⟨x,a,u,rfl,rfl,p,q⟩ := h
  obtain ⟨y,b,v,rfl,rfl,r,s⟩ := g
  refine ⟨_, (K.obj 1 0).add a b, _, rfl, rfl, ?_, ?_⟩
  · simp only [AbHom.map_add, p, r]
  · simp only [AbHom.map_add, q, s]

lemma dk (z : E2_01 K) : d2Rel K z (zeroE2_20 K) ↔ ∃ x, edge K x = z := by
  constructor
  · rintro ⟨x,a,u,rfl,e,p,q⟩
    obtain ⟨b, hb, eb⟩ := b20 e
    simp only [AbGroup.zero_add] at eb
    refine ⟨Quot.mk _ ⟨(K.obj 1 0).add a ((K.obj 1 0).neg b), x.val, ?_, ?_, x.dv_eq⟩, rfl⟩
    · rw [AbHom.map_add, mn, ← q, ← eb, rn]
    · rw [AbHom.map_add, mn, hb, nz, AbGroup.add_zero, p]
  · rintro ⟨x,rfl⟩
    induction x using Quot.ind with | _ x =>
    exact ⟨_, x.x10, _, rfl, rfl, x.cross_eq.symm, x.dh10_eq.symm⟩

lemma ik (w : E2_20 K) : inf2 K w = zeroH2Tot K ↔ ∃ z, d2Rel K z w := by
  constructor
  · induction w using Quot.ind with | _ w =>
    intro h
    obtain ⟨a,b,p,q,r⟩ := b2 h.symm
    simp only [AbGroup.zero_add] at p q r
    have e : (K.dv 1 0).toFun a = (K.dh 0 1).toFun b :=
      cancel (((K.obj 1 1).add_left_neg _).trans q)
    exact ⟨_, ⟨b,r.symm,a,e⟩, a, w, rfl, rfl, e, p⟩
  · rintro ⟨_,x,a,u,rfl,rfl,p,q⟩
    symm
    apply Quot.sound
    refine ⟨a,x.val,?_,?_,?_⟩
    · simpa only [AbGroup.zero_add] using q
    · simp only [AbGroup.zero_add, p, AbGroup.add_left_neg]
    · simp only [AbGroup.zero_add, x.dv_eq]

variable (R : SectionRetraction K)

lemma ret2 (w : E2_20 K) : eStar2 R (inf2 K w) = w := by
  induction w using Quot.ind with | _ w =>
  apply Quot.sound
  exact ⟨(K.obj 1 0).zero, mz _, by simp only [mz, AbGroup.add_zero, R.e2_retr w]⟩

lemma ret1 (y : E2_10 K) : eStar1 R (inf1 K y) = y := by
  induction y using Quot.ind with | _ y =>
  apply Quot.sound
  exact ⟨(K.obj 0 0).zero, mz _, by simp only [mz, AbGroup.add_zero, R.e1_retr y]⟩

include R in
lemma inj2 (x y : E2_20 K) (h : inf2 K x = inf2 K y) : x = y := by
  rw [← ret2 R x, ← ret2 R y, h]

include R in
lemma vanish (z : E2_01 K) : d2Rel K z (zeroE2_20 K) := by
  obtain ⟨w,h,_⟩ := total z
  have e := inj2 R w (zeroE2_20 K) ((ik w).mpr ⟨z,h⟩)
  exact e ▸ h

include R in
lemma sur (z : E2_01 K) : ∃ x, edge K x = z := (dk z).mp (vanish R z)

lemma ra (x y : H1Tot K) :
    eStar1 R (addH1Tot K x y) = addE2_10 K (eStar1 R x) (eStar1 R y) := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  apply Quot.sound
  refine ⟨(K.obj 0 0).zero, mz _, ?_⟩
  simp only [mz, AbGroup.add_zero]
  exact (R.e1_add (x.x10,x.x01) (y.x10,y.x01)).symm

lemma az (x : E2_10 K) : addE2_10 K x (zeroE2_10 K) = x := by
  induction x using Quot.ind with | _ x =>
  apply Quot.sound
  exact ⟨(K.obj 0 0).zero, mz _, by simp only [mz, AbGroup.add_zero]⟩

lemma hz (x : H1Tot K) : addH1Tot K (inf1 K (zeroE2_10 K)) x = x := by
  induction x using Quot.ind with | _ x =>
  apply Quot.sound
  exact ⟨(K.obj 0 0).zero, by simp only [mz, AbGroup.zero_add, AbGroup.add_zero],
    by simp only [mz, AbGroup.zero_add, AbGroup.add_zero]⟩

lemma inverse (x : E2_10 K) : ∃ t, addE2_10 K t x = zeroE2_10 K := by
  induction x using Quot.ind with | _ x =>
  refine ⟨Quot.mk _ ⟨(K.obj 1 0).neg x.val, by rw [mn,x.dv_eq,nz],
    by rw [mn,x.dh_eq,nz]⟩, ?_⟩
  apply Quot.sound
  exact ⟨(K.obj 0 0).zero, mz _, by simp only [mz, AbGroup.add_left_neg, AbGroup.add_zero]⟩

lemma normalized (z : E2_01 K) : ∃ x, edge K x = z ∧ eStar1 R x = zeroE2_10 K ∧
    ∀ y, edge K y = z → eStar1 R y = zeroE2_10 K → y = x := by
  obtain ⟨u, rfl⟩ := sur R z
  obtain ⟨t, ht⟩ := inverse (eStar1 R u)
  let x := addH1Tot K (inf1 K t) u
  have p : edge K x = edge K u := by
    unfold x
    rw [ea, (ker _).mpr ⟨t,rfl⟩]
    induction u using Quot.ind with | _ u =>
    apply Quot.sound
    exact ⟨(K.obj 0 0).zero, by simp only [mz, AbGroup.zero_add, AbGroup.add_zero]⟩
  have q : eStar1 R x = zeroE2_10 K := by
    unfold x
    rw [ra, ret1, ht]
  refine ⟨x,p,q,?_⟩
  intro y e f
  obtain ⟨a, ha⟩ := fiber x y (p.trans e.symm)
  rw [← ha, ra, ret1, q, az] at f
  rw [← ha, f, hz]

lemma oz : addE2_01 K (zeroE2_01 K) (zeroE2_01 K) = zeroE2_01 K := by
  apply Quot.sound
  exact ⟨(K.obj 0 0).zero, by simp only [mz, AbGroup.add_zero]⟩

variable (D : EllipticLerayData)

lemma zs : D.E2_10_to_Ext1S (zeroE2_10 D.K) = D.Ext1_S_H.zero := by
  apply idem
  rw [← D.E2_10_map_add, az]

lemma zo : D.E2_01_to_HomS (zeroE2_01 D.K) = D.Hom_S_Hdual_H.zero := by
  apply idem
  rw [← D.E2_01_map_add, oz]

lemma split (y : D.Ext1_S_H.carrier) : ellipticSplit D (ellipticInf D y) = y := by
  unfold ellipticSplit ellipticInf
  rw [D.H1Tot_left_inv, ret1, D.E2_10_right_inv]

lemma transport (u : D.Hom_S_Hdual_H.carrier) :
    ∃ x, ellipticEdge D x = u ∧ ellipticSplit D x = D.Ext1_S_H.zero ∧
      ∀ y, ellipticEdge D y = u → ellipticSplit D y = D.Ext1_S_H.zero → y = x := by
  obtain ⟨x,p,q,h⟩ := normalized D.sectionRetr (D.HomS_to_E2_01 u)
  refine ⟨D.H1Tot_to_Ext1G x, ?_, ?_, ?_⟩
  · unfold ellipticEdge
    rw [D.H1Tot_left_inv, p, D.E2_01_right_inv]
  · unfold ellipticSplit
    rw [D.H1Tot_left_inv, q, zs]
  · intro y a b
    unfold ellipticEdge at a
    unfold ellipticSplit at b
    have e := congrArg D.HomS_to_E2_01 a
    rw [D.E2_01_left_inv] at e
    have f := congrArg D.Ext1S_to_E2_10 (b.trans (zs D).symm)
    rw [D.E2_10_left_inv, D.E2_10_left_inv] at f
    rw [← h _ e f, D.H1Tot_right_inv]

def productR : SectionRetraction ellipticProductBicomplex where
  e0 a := a
  e1 x := x.1
  e2 x := x.1
  e0_dv _ := rfl
  e1_dv _ := rfl
  e2_dv _ := rfl
  e1_add _ _ := rfl
  e2_add _ _ := rfl
  e1_dh_of_cocycle _ := rfl
  e2_dh_of_cocycle _ := rfl
  e1_d0 _ := rfl
  e2_d1 _ _ := rfl
  e1_retr _ := rfl
  e2_retr _ := rfl

def pc (a b : Int) : E2_01 ellipticProductBicomplex :=
  Quot.mk _ ⟨(a,b), rfl, (0 : Int), rfl⟩

def tw : E2_20 twistedBicomplex := Quot.mk _ ⟨(1 : Int), rfl, rfl⟩
def tz : E2_01 twistedBicomplex := Quot.mk _ ⟨(1 : Int), rfl, (1 : Int), rfl⟩

lemma td : d2Rel twistedBicomplex tz tw := ⟨_, (1 : Int), _, rfl, rfl, rfl, rfl⟩

lemma tn : tw ≠ zeroE2_20 twistedBicomplex := by
  intro h
  obtain ⟨a,p,q⟩ := b20 h
  change a = (0 : Int) at p
  subst a
  exact absurd (show (0 : Int) = 1 from q) (by decide)

end OMA.Aux_mo_299070

open OMA.S_mo_299070 OMA.Aux_mo_299070

theorem OMA.solution : type_of% @OMA.S_mo_299070.main := by
  refine ⟨fun K => ⟨inj, ia, ea, ker, total, da, dk, ik⟩,
    fun K R => ⟨ret2 R, inj2 R, vanish R, sur R, ret1 R, normalized R⟩, ?_, ?_, ?_⟩
  · intro D
    refine ⟨?_, ?_, ?_, ?_, ?_, OMA.Aux_mo_299070.split D, transport D⟩
    · intro x y h
      rw [← OMA.Aux_mo_299070.split D x, ← OMA.Aux_mo_299070.split D y, h]
    · intro x y
      unfold ellipticInf
      have h := D.E2_10_map_add (D.Ext1S_to_E2_10 x) (D.Ext1S_to_E2_10 y)
      rw [D.E2_10_right_inv, D.E2_10_right_inv] at h
      rw [← h, D.E2_10_left_inv, ia, D.H1Tot_map_add]
    · intro x y
      unfold ellipticEdge
      have h := D.H1Tot_map_add (D.Ext1G_to_H1Tot x) (D.Ext1G_to_H1Tot y)
      rw [D.H1Tot_right_inv, D.H1Tot_right_inv] at h
      rw [← h, D.H1Tot_left_inv, ea, D.E2_01_map_add]
    · intro x
      constructor
      · intro h
        unfold ellipticEdge at h
        have e := congrArg D.HomS_to_E2_01 (h.trans (zo D).symm)
        rw [D.E2_01_left_inv, D.E2_01_left_inv] at e
        obtain ⟨y,hy⟩ := (ker _).mp e
        refine ⟨D.E2_10_to_Ext1S y, ?_⟩
        unfold ellipticInf
        rw [D.E2_10_left_inv, hy, D.H1Tot_right_inv]
      · rintro ⟨y,rfl⟩
        unfold ellipticEdge ellipticInf
        rw [D.H1Tot_left_inv, (ker _).mpr ⟨_,rfl⟩, zo]
    · intro u
      obtain ⟨x,h,_⟩ := transport D u
      exact ⟨x,h⟩
  · refine ⟨⟨productR⟩, ⟨Quot.mk _ ⟨(1 : Int), rfl, rfl⟩, ?_⟩,
      ⟨pc 1 0, pc 0 1, ?_, ?_, ?_⟩, ⟨Quot.mk _ ⟨(1 : Int), rfl, rfl⟩, ?_⟩⟩
    · intro h
      obtain ⟨_,_,p⟩ := b10 h
      exact absurd (show (0 : Int) = 1 from p) (by decide)
    · intro h
      obtain ⟨_,p⟩ := b01 h
      exact absurd (show ((0,0) : Int × Int) = (1,0) from p) (by decide)
    · intro h
      obtain ⟨_,p⟩ := b01 h
      exact absurd (show ((0,0) : Int × Int) = (0,1) from p) (by decide)
    · intro h
      obtain ⟨_,p⟩ := b01 h
      exact absurd (show ((0,1) : Int × Int) = (1,0) from p) (by decide)
    · intro h
      obtain ⟨_,_,p⟩ := b20 h
      exact absurd (show (0 : Int) = 1 from p) (by decide)
  · exact ⟨⟨tz,tw,td,tn,fun x h => tn (unique td ((dk tz).mpr ⟨x,h⟩))⟩,
      fun R => tn (unique td (vanish R tz))⟩
