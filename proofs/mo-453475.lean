import OMAStatements.S_mo_453475
import Mathlib

-- Problem: mo-453475
-- Upstream: https://mathoverflow.net/questions/453475
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_453475

open OMA.S_mo_453475

/-! Basic group algebra for `GroupObj`. -/

theorem g_inv_mul_cancel_left.{v} (G : GroupObj.{v}) (a b : G.Carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem g_mul_inv_cancel_left.{v} (G : GroupObj.{v}) (a b : G.Carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem g_inv_eq_of_mul.{v} (G : GroupObj.{v}) (a b : G.Carrier) (h : G.mul a b = G.one) :
    G.inv a = b := by
  have h2 := g_inv_mul_cancel_left G a b
  rw [h, G.mul_one] at h2
  exact h2

theorem g_inv_one.{v} (G : GroupObj.{v}) : G.inv G.one = G.one :=
  g_inv_eq_of_mul G _ _ (G.one_mul G.one)

theorem g_inv_inv.{v} (G : GroupObj.{v}) (a : G.Carrier) : G.inv (G.inv a) = a :=
  g_inv_eq_of_mul G _ _ (G.inv_mul a)

theorem g_mul_inv_rev.{v} (G : GroupObj.{v}) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply g_inv_eq_of_mul
  rw [G.mul_assoc, g_mul_inv_cancel_left, G.mul_inv]

theorem r_act_one.{v} {Γ H : GroupObj.{v}} (ρ : GrpAutAction Γ H) (γ : Γ.Carrier) :
    ρ.act γ H.one = H.one := by
  have h := ρ.act_mul_elem γ H.one H.one
  rw [H.one_mul] at h
  have h2 := g_inv_mul_cancel_left H (ρ.act γ H.one) (ρ.act γ H.one)
  rw [← h, H.inv_mul] at h2
  exact h2.symm

theorem r_act_inv.{v} {Γ H : GroupObj.{v}} (ρ : GrpAutAction Γ H) (γ : Γ.Carrier)
    (h : H.Carrier) : ρ.act γ (H.inv h) = H.inv (ρ.act γ h) := by
  symm
  apply g_inv_eq_of_mul
  rw [← ρ.act_mul_elem, H.mul_inv, r_act_one]

theorem r_act_act_inv.{v} {Γ H : GroupObj.{v}} (ρ : GrpAutAction Γ H) (γ : Γ.Carrier)
    (h : H.Carrier) : ρ.act γ (ρ.act (Γ.inv γ) h) = h := by
  rw [← ρ.act_mul_grp, Γ.mul_inv, ρ.act_one]

theorem r_act_inv_act.{v} {Γ H : GroupObj.{v}} (ρ : GrpAutAction Γ H) (γ : Γ.Carrier)
    (h : H.Carrier) : ρ.act (Γ.inv γ) (ρ.act γ h) = h := by
  rw [← ρ.act_mul_grp, Γ.inv_mul, ρ.act_one]

/-! Conjugation in the semidirect product. -/

theorem conj_conj.{v} {H Γ : GroupObj.{v}} (ρ : GrpAutAction Γ H) (a b : H.Carrier)
    (x : SdpCarrier H Γ) :
    sdpConjLeft ρ a (sdpConjLeft ρ b x) = sdpConjLeft ρ (H.mul a b) x := by
  simp only [sdpConjLeft, GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
    GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
    g_inv_one, g_inv_inv, g_mul_inv_rev, GrpAutAction.act_mul_elem, GrpAutAction.act_mul_grp,
    GrpAutAction.act_one, r_act_one, r_act_inv, r_act_act_inv, r_act_inv_act]

theorem conj_one.{v} {H Γ : GroupObj.{v}} (ρ : GrpAutAction Γ H) (x : SdpCarrier H Γ) :
    sdpConjLeft ρ H.one x = x := by
  obtain ⟨x1, x2⟩ := x
  simp only [sdpConjLeft, GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
    GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
    g_inv_one, g_inv_inv, g_mul_inv_rev, GrpAutAction.act_mul_elem, GrpAutAction.act_mul_grp,
    GrpAutAction.act_one, r_act_one, r_act_inv, r_act_act_inv, r_act_inv_act]

theorem conj_hom.{v} {H Γ : GroupObj.{v}} (ρ : GrpAutAction Γ H) (g : H.Carrier)
    (x y : SdpCarrier H Γ) :
    sdpConjLeft ρ g (sdpMul ρ x y) = sdpMul ρ (sdpConjLeft ρ g x) (sdpConjLeft ρ g y) := by
  simp only [sdpConjLeft, sdpMul, GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
    GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
    g_inv_one, g_inv_inv, g_mul_inv_rev, GrpAutAction.act_mul_elem, GrpAutAction.act_mul_grp,
    GrpAutAction.act_one, r_act_one, r_act_inv, r_act_act_inv, r_act_inv_act]

theorem conj_isHom.{v} {D : DualLeviData.{v}} {WD : GroupObj.{v}} {π : GrpHom WD D.Gamma}
    (φ : LParam D WD π) (g : D.Ghat.Carrier) :
    IsSdpHom D (fun x => sdpConjLeft D.rho g (φ.toFun x)) := by
  intro x y
  show sdpConjLeft D.rho g (φ.toFun (WD.mul x y)) =
    sdpMul D.rho (sdpConjLeft D.rho g (φ.toFun x)) (sdpConjLeft D.rho g (φ.toFun y))
  rw [φ.isHom x y, conj_hom]

/-! Part 1. -/

theorem part1.{v} (H Γ : GroupObj.{v}) (ρ : GrpAutAction Γ H) :
      (∀ x y z, sdpMul ρ (sdpMul ρ x y) z = sdpMul ρ x (sdpMul ρ y z)) ∧
      (∀ x, sdpMul ρ (sdpOne H Γ) x = x) ∧
      (∀ x, sdpMul ρ x (sdpOne H Γ) = x) ∧
      (∀ x, sdpMul ρ (sdpInv ρ x) x = sdpOne H Γ) ∧
      (∀ x, sdpMul ρ x (sdpInv ρ x) = sdpOne H Γ) ∧
      (∀ g x, sdpConjLeft ρ g x =
        sdpMul ρ (sdpMul ρ (g, Γ.one) x) (sdpInv ρ (g, Γ.one))) := by
  refine ⟨fun x y z => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun g x => ?_⟩ <;>
  · obtain ⟨x1, x2⟩ := x
    simp only [sdpMul, sdpOne, sdpInv, sdpConjLeft, GroupObj.mul_assoc, GroupObj.one_mul,
      GroupObj.mul_one, GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left,
      g_mul_inv_cancel_left, g_inv_one, g_inv_inv, g_mul_inv_rev, GrpAutAction.act_mul_elem,
      GrpAutAction.act_mul_grp, GrpAutAction.act_one, r_act_one, r_act_inv, r_act_act_inv,
      r_act_inv_act]

/-! Part 2. -/

theorem mc_refl.{v} {D : DualLeviData.{v}} {WD : GroupObj.{v}} {π : GrpHom WD D.Gamma}
    (φ : LParam D WD π) : MhatConjugate φ φ :=
  ⟨D.Ghat.one, D.Mhat.one_mem, fun _ => (conj_one D.rho _).symm⟩

theorem mc_symm.{v} {D : DualLeviData.{v}} {WD : GroupObj.{v}} {π : GrpHom WD D.Gamma}
    (φ ψ : LParam D WD π) (h : MhatConjugate φ ψ) : MhatConjugate ψ φ := by
  obtain ⟨m, hm, hx⟩ := h
  refine ⟨D.Ghat.inv m, D.Mhat.inv_mem hm, fun x => ?_⟩
  rw [hx, conj_conj, D.Ghat.inv_mul, conj_one]

theorem mc_trans.{v} {D : DualLeviData.{v}} {WD : GroupObj.{v}} {π : GrpHom WD D.Gamma}
    (φ ψ χ : LParam D WD π) (h1 : MhatConjugate φ ψ) (h2 : MhatConjugate ψ χ) :
    MhatConjugate φ χ := by
  obtain ⟨m1, hm1, hx1⟩ := h1
  obtain ⟨m2, hm2, hx2⟩ := h2
  exact ⟨D.Ghat.mul m2 m1, D.Mhat.mul_mem hm2 hm1, fun x => by rw [hx2, hx1, conj_conj]⟩

def wact.{v} (D : DualLeviData.{v}) (WD : GroupObj.{v}) (π : GrpHom WD D.Gamma)
    (w : D.Ghat.Carrier) (hw : IsGammaInvWeyl D w) (hM : NormalizesMhat D w)
    (φ : LParam D WD π) : LParam D WD π where
  toFun x := sdpConjLeft D.rho w (φ.toFun x)
  isHom := conj_isHom φ w
  proj_eq x := φ.proj_eq x
  mem_Mhat x := by
    show D.Mhat.mem (sdpConjLeft D.rho w (φ.toFun x)).1
    have e : (sdpConjLeft D.rho w (φ.toFun x)).1 =
        D.Ghat.mul (D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1) (D.Ghat.inv w))
          (D.Ghat.mul w (D.rho.act (φ.toFun x).2 (D.Ghat.inv w))) := by
      simp only [sdpConjLeft, GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
        GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
        g_inv_one, g_inv_inv, g_mul_inv_rev, GrpAutAction.act_mul_elem,
        GrpAutAction.act_mul_grp, GrpAutAction.act_one, r_act_one, r_act_inv, r_act_act_inv,
        r_act_inv_act]
    rw [e]
    exact D.Mhat.mul_mem (hM _ (φ.mem_Mhat x)).1 (D.That_sub_Mhat (hw.2 _))

theorem part2.{v} (D : DualLeviData.{v}) (WD : GroupObj.{v}) (π : GrpHom WD D.Gamma) :
      (∀ φ : LParam D WD π, MhatConjugate φ φ) ∧
      (∀ φ ψ : LParam D WD π, MhatConjugate φ ψ → MhatConjugate ψ φ) ∧
      (∀ φ ψ χ : LParam D WD π, MhatConjugate φ ψ → MhatConjugate ψ χ → MhatConjugate φ χ) ∧
      ∃ (act : ∀ (w : D.Ghat.Carrier), IsGammaInvWeyl D w → NormalizesMhat D w →
          LParam D WD π → LParam D WD π),
        (∀ w hw hM φ x, (act w hw hM φ).toFun x = sdpConjLeft D.rho w (φ.toFun x)) ∧
        (∀ w, IsGammaInvWeyl D w →
          (∀ γ, D.That.mem (twistCocycle D.rho w γ)) ∧
          IsOneCocycle D.rho (twistCocycle D.rho w)) ∧
        (∀ w₁ w₂ hw₁ hw₂ hM₁ hM₂, SameWeyl D w₁ w₂ → ∀ φ,
          MhatConjugate (act w₁ hw₁ hM₁ φ) (act w₂ hw₂ hM₂ φ)) ∧
        (∀ w hw hM φ₁ φ₂, MhatConjugate φ₁ φ₂ →
          MhatConjugate (act w hw hM φ₁) (act w hw hM φ₂)) ∧
        (∀ w₁ w₂ hw₁ hw₂ hM₁ hM₂ hw₁₂ hM₁₂ φ,
          MhatConjugate (act (D.Ghat.mul w₁ w₂) hw₁₂ hM₁₂ φ)
            (act w₁ hw₁ hM₁ (act w₂ hw₂ hM₂ φ))) ∧
        (∀ w hw hM, D.Mhat.mem w → ∀ φ, MhatConjugate φ (act w hw hM φ)) ∧
        (∀ w hw hM, (∀ γ, D.rho.act γ w = w) → ∀ φ x,
          (act w hw hM φ).toFun x = naiveConj w (φ.toFun x)) := by
  refine ⟨mc_refl, mc_symm, mc_trans, wact D WD π, fun _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    refine ⟨fun γ => hw.2 γ, fun γ1 γ2 => ?_⟩
    simp only [twistCocycle, GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
      GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
      g_inv_one, g_inv_inv, g_mul_inv_rev, GrpAutAction.act_mul_elem,
      GrpAutAction.act_mul_grp, GrpAutAction.act_one, r_act_one, r_act_inv, r_act_act_inv,
      r_act_inv_act]
  · intro w1 w2 hw1 hw2 hM1 hM2 hs φ
    refine ⟨D.Ghat.mul w2 (D.Ghat.inv w1), D.That_sub_Mhat hs, fun x => ?_⟩
    show sdpConjLeft D.rho w2 (φ.toFun x) =
      sdpConjLeft D.rho (D.Ghat.mul w2 (D.Ghat.inv w1)) (sdpConjLeft D.rho w1 (φ.toFun x))
    rw [conj_conj, D.Ghat.mul_assoc, D.Ghat.inv_mul, D.Ghat.mul_one]
  · rintro w hw hM φ1 φ2 ⟨m, hm, hx⟩
    refine ⟨D.Ghat.mul (D.Ghat.mul w m) (D.Ghat.inv w), (hM m hm).1, fun x => ?_⟩
    show sdpConjLeft D.rho w (φ2.toFun x) =
      sdpConjLeft D.rho (D.Ghat.mul (D.Ghat.mul w m) (D.Ghat.inv w))
        (sdpConjLeft D.rho w (φ1.toFun x))
    rw [hx, conj_conj, conj_conj, D.Ghat.mul_assoc (D.Ghat.mul w m), D.Ghat.inv_mul,
      D.Ghat.mul_one]
  · intro w1 w2 hw1 hw2 hM1 hM2 hw12 hM12 φ
    refine ⟨D.Ghat.one, D.Mhat.one_mem, fun x => ?_⟩
    show sdpConjLeft D.rho w1 (sdpConjLeft D.rho w2 (φ.toFun x)) =
      sdpConjLeft D.rho D.Ghat.one (sdpConjLeft D.rho (D.Ghat.mul w1 w2) (φ.toFun x))
    rw [conj_one, conj_conj]
  · intro w hw hM hmem φ
    exact ⟨w, hmem, fun _ => rfl⟩
  · intro w hw hM hfix φ x
    show sdpConjLeft D.rho w (φ.toFun x) = naiveConj w (φ.toFun x)
    simp only [sdpConjLeft, naiveConj, r_act_inv, hfix]

/-! Part 3: a concrete example built on the dihedral group of order 6. -/

def s3mul (x y : Fin 6) : Fin 6 :=
  ⟨((x.val % 3 + (if x.val / 3 = 0 then y.val % 3 else 2 * (y.val % 3))) % 3
      + 3 * ((x.val / 3 + y.val / 3) % 2)) % 6, Nat.mod_lt _ (by decide)⟩

def s3inv (x : Fin 6) : Fin 6 :=
  ⟨(if x.val / 3 = 0 then (2 * x.val) % 3 else x.val) % 6, Nat.mod_lt _ (by decide)⟩

theorem s3_assoc : ∀ a b c : Fin 6, s3mul (s3mul a b) c = s3mul a (s3mul b c) := by
  decide +kernel

theorem s3_one_mul : ∀ a : Fin 6, s3mul 0 a = a := by decide +kernel

theorem s3_mul_one : ∀ a : Fin 6, s3mul a 0 = a := by decide +kernel

theorem s3_inv_mul : ∀ a : Fin 6, s3mul (s3inv a) a = 0 := by decide +kernel

theorem s3_mul_inv : ∀ a : Fin 6, s3mul a (s3inv a) = 0 := by decide +kernel

abbrev S3 : GroupObj.{0} where
  Carrier := Fin 6
  one := 0
  mul := s3mul
  inv := s3inv
  mul_assoc := s3_assoc
  one_mul := s3_one_mul
  mul_one := s3_mul_one
  inv_mul := s3_inv_mul
  mul_inv := s3_mul_inv

theorem z2_assoc : ∀ a b c : Fin 2, a + b + c = a + (b + c) := by decide +kernel

theorem z2_one_mul : ∀ a : Fin 2, 0 + a = a := by decide +kernel

theorem z2_mul_one : ∀ a : Fin 2, a + 0 = a := by decide +kernel

theorem z2_inv_mul : ∀ a : Fin 2, a + a = 0 := by decide +kernel

abbrev Z2 : GroupObj.{0} where
  Carrier := Fin 2
  one := 0
  mul a b := a + b
  inv a := a
  mul_assoc := z2_assoc
  one_mul := z2_one_mul
  mul_one := z2_mul_one
  inv_mul := z2_inv_mul
  mul_inv := z2_inv_mul

def actA (γ : Fin 2) (h : Fin 6) : Fin 6 :=
  if γ.val = 0 then h else s3mul (s3mul 3 h) 3

theorem actA_one : ∀ h : Fin 6, actA 0 h = h := by decide +kernel

theorem actA_mul_grp : ∀ (γ₁ γ₂ : Fin 2) (h : Fin 6), actA (γ₁ + γ₂) h = actA γ₁ (actA γ₂ h) := by
  decide +kernel

theorem actA_mul_elem : ∀ (γ : Fin 2) (h₁ h₂ : Fin 6),
    actA γ (s3mul h₁ h₂) = s3mul (actA γ h₁) (actA γ h₂) := by
  decide +kernel

theorem actA_zero : ∀ γ : Fin 2, actA γ 0 = 0 := by decide +kernel

abbrev rhoA : GrpAutAction Z2 S3 where
  act := actA
  act_one := actA_one
  act_mul_grp := actA_mul_grp
  act_mul_elem := actA_mul_elem

abbrev fullS3 : SubgroupPred S3 where
  mem _ := True
  one_mem := trivial
  mul_mem := fun _ _ => trivial
  inv_mem := fun _ => trivial

abbrev DA : DualLeviData.{0} where
  Ghat := S3
  That := fullS3
  Mhat := fullS3
  That_sub_Mhat := fun _ => trivial
  Gamma := Z2
  rho := rhoA
  rho_pres_That := by intros; trivial
  rho_pres_Mhat := by intros; trivial

abbrev idZ2 : GrpHom Z2 Z2 where
  toFun x := x
  map_mul _ _ := rfl

def phiF (x : Fin 2) : Fin 6 × Fin 2 := if x.val = 0 then (0, 0) else (3, 1)

theorem phiF_hom : ∀ x y : Fin 2,
    phiF (x + y) = (s3mul (phiF x).1 (actA (phiF x).2 (phiF y).1), (phiF x).2 + (phiF y).2) := by
  decide +kernel

theorem phiF_proj : ∀ x : Fin 2, (phiF x).2 = x := by decide +kernel

abbrev phiA : LParam DA Z2 idZ2 where
  toFun := phiF
  isHom := phiF_hom
  proj_eq := phiF_proj
  mem_Mhat := fun _ => trivial

theorem naive_fail : ¬ (∀ x y : Fin 2,
    ((s3mul (s3mul 1 (phiF (x + y)).1) (s3inv 1), (phiF (x + y)).2) : Fin 6 × Fin 2) =
      (s3mul (s3mul (s3mul 1 (phiF x).1) (s3inv 1))
        (actA (phiF x).2 (s3mul (s3mul 1 (phiF y).1) (s3inv 1))),
        (phiF x).2 + (phiF y).2)) := by
  decide +kernel

theorem part3 :
    (∃ (D : DualLeviData.{0}) (WD : GroupObj.{0}) (π : GrpHom WD D.Gamma)
       (w : D.Ghat.Carrier) (_ : IsGammaInvWeyl D w) (_ : NormalizesMhat D w)
       (φ : LParam D WD π),
      IsSdpHom D (fun x => sdpConjLeft D.rho w (φ.toFun x)) ∧
      ¬ IsSdpHom D (fun x => naiveConj w (φ.toFun x))) :=
  ⟨DA, Z2, idZ2, (1 : Fin 6), ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ => trivial⟩,
    fun _ _ => ⟨trivial, trivial⟩, phiA, conj_isHom phiA _, naive_fail⟩

/-! Part 4: trivial torus and Levi inside the same group. -/

abbrev trivS3 : SubgroupPred S3 where
  mem x := x = S3.one
  one_mem := rfl
  mul_mem := by
    intro a b ha hb
    subst ha
    subst hb
    rfl
  inv_mem := by
    intro a ha
    subst ha
    rfl

abbrev DB : DualLeviData.{0} where
  Ghat := S3
  That := trivS3
  Mhat := trivS3
  That_sub_Mhat := fun h => h
  Gamma := Z2
  rho := rhoA
  rho_pres_That := by
    intro γ t ht
    subst ht
    exact actA_zero γ
  rho_pres_Mhat := by
    intro γ t ht
    subst ht
    exact actA_zero γ

theorem nb1 : s3mul 1 (actA 1 (s3inv 1)) ≠ 0 := by decide +kernel

theorem nb2 : s3mul (s3mul 1 0) (actA 1 (s3inv 1)) ≠ 0 := by decide +kernel

theorem nb3 : s3mul (s3mul 1 0) (s3inv 1) = 0 ∧ s3mul (s3mul (s3inv 1) 0) 1 = 0 := by
  decide +kernel

theorem part4 :
    (∃ (D : DualLeviData.{0}) (w : D.Ghat.Carrier),
      InNormT D w ∧ NormalizesMhat D w ∧ ¬ IsGammaInvWeyl D w ∧
      ∃ (m : D.Ghat.Carrier) (γ : D.Gamma.Carrier),
        D.Mhat.mem m ∧ ¬ D.Mhat.mem (sdpConjLeft D.rho w (m, γ)).1) := by
  refine ⟨DB, (1 : Fin 6), ?_, ?_, ?_, (0 : Fin 6), (1 : Fin 2), rfl, nb2⟩
  · intro t ht
    have ht' : t = (0 : Fin 6) := ht
    subst ht'
    exact nb3
  · intro t ht
    have ht' : t = (0 : Fin 6) := ht
    subst ht'
    exact nb3
  · intro h
    exact nb1 (h.2 (1 : Fin 2))

/-! Part 5: the representation side. -/

theorem rep_act2.{v} {L : LeviNormalizerData.{v}} (σ : RepObj (leviGroup L))
    (a b c d : L.GF.Carrier) (ha : L.MF.mem a) (hb : L.MF.mem b) (hc : L.MF.mem c)
    (hd : L.MF.mem d) (h : L.GF.mul a b = L.GF.mul c d) (v : σ.Space) :
    σ.act ⟨a, ha⟩ (σ.act ⟨b, hb⟩ v) = σ.act ⟨c, hc⟩ (σ.act ⟨d, hd⟩ v) := by
  have e1 := σ.act_mul ⟨a, ha⟩ ⟨b, hb⟩ v
  have e2 := σ.act_mul ⟨c, hc⟩ ⟨d, hd⟩ v
  have e : (leviGroup L).mul ⟨a, ha⟩ ⟨b, hb⟩ = (leviGroup L).mul ⟨c, hc⟩ ⟨d, hd⟩ :=
    Subtype.ext h
  exact e1.symm.trans ((congrArg (fun z => σ.act z v) e).trans e2)

theorem rep_act1.{v} {L : LeviNormalizerData.{v}} (σ : RepObj (leviGroup L))
    (a c : L.GF.Carrier) (ha : L.MF.mem a) (hc : L.MF.mem c) (h : a = c) (v : σ.Space) :
    σ.act ⟨a, ha⟩ v = σ.act ⟨c, hc⟩ v := by
  subst h
  rfl

theorem rep_act_one.{v} {L : LeviNormalizerData.{v}} (σ : RepObj (leviGroup L))
    (a b : L.GF.Carrier) (ha : L.MF.mem a) (hb : L.MF.mem b)
    (h : L.GF.mul a b = L.GF.one) (v : σ.Space) :
    σ.act ⟨a, ha⟩ (σ.act ⟨b, hb⟩ v) = v := by
  have e1 := σ.act_mul ⟨a, ha⟩ ⟨b, hb⟩ v
  have e : (leviGroup L).mul ⟨a, ha⟩ ⟨b, hb⟩ = (leviGroup L).one := Subtype.ext h
  exact e1.symm.trans ((congrArg (fun z => σ.act z v) e).trans (σ.act_one v))

theorem twist_iso.{v} (L : LeviNormalizerData.{v}) (n1 n2 : L.GF.Carrier)
    (hn1 : L.NF.mem n1) (hn2 : L.NF.mem n2) (hk : L.MF.mem (L.GF.mul n2 (L.GF.inv n1)))
    (σ : RepObj (leviGroup L)) :
    Nonempty (RepIso (twistRep L n1 hn1 σ) (twistRep L n2 hn2 σ)) := by
  have hu : L.MF.mem (L.GF.mul (L.GF.inv n1) n2) := by
    have h := (L.NF_norm_MF hn1 hk).1
    simpa only [GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
      GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
      g_inv_one, g_inv_inv, g_mul_inv_rev] using h
  have hu' : L.MF.mem (L.GF.inv (L.GF.mul (L.GF.inv n1) n2)) := L.MF.inv_mem hu
  exact ⟨{
    toFun := fun v => σ.act ⟨_, hu'⟩ v
    invFun := fun v => σ.act ⟨_, hu⟩ v
    left_inv := fun v => rep_act_one σ _ _ hu hu' (L.GF.mul_inv _) v
    right_inv := fun v => rep_act_one σ _ _ hu' hu (L.GF.inv_mul _) v
    equivar := fun m v => by
      show σ.act ⟨L.GF.inv (L.GF.mul (L.GF.inv n1) n2), hu'⟩
          (σ.act ⟨L.GF.mul (L.GF.mul (L.GF.inv n1) m.1) n1, (L.NF_norm_MF hn1 m.2).1⟩ v) =
        σ.act ⟨L.GF.mul (L.GF.mul (L.GF.inv n2) m.1) n2, (L.NF_norm_MF hn2 m.2).1⟩
          (σ.act ⟨L.GF.inv (L.GF.mul (L.GF.inv n1) n2), hu'⟩ v)
      apply rep_act2
      simp only [GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
        GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
        g_inv_one, g_inv_inv, g_mul_inv_rev] }⟩

theorem twist_triv.{v} (L : LeviNormalizerData.{v}) (n : L.GF.Carrier) (hn : L.NF.mem n)
    (hnM : L.MF.mem n) (σ : RepObj (leviGroup L)) :
    Nonempty (RepIso (twistRep L n hn σ) σ) := by
  have hi : L.MF.mem (L.GF.inv n) := L.MF.inv_mem hnM
  exact ⟨{
    toFun := fun v => σ.act ⟨n, hnM⟩ v
    invFun := fun v => σ.act ⟨L.GF.inv n, hi⟩ v
    left_inv := fun v => rep_act_one σ _ _ hi hnM (L.GF.inv_mul n) v
    right_inv := fun v => rep_act_one σ _ _ hnM hi (L.GF.mul_inv n) v
    equivar := fun m v => by
      show σ.act ⟨n, hnM⟩
          (σ.act ⟨L.GF.mul (L.GF.mul (L.GF.inv n) m.1) n, (L.NF_norm_MF hn m.2).1⟩ v) =
        σ.act ⟨m.1, m.2⟩ (σ.act ⟨n, hnM⟩ v)
      apply rep_act2
      simp only [GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
        GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
        g_inv_one, g_inv_inv, g_mul_inv_rev] }⟩

theorem twist_mul.{v} (L : LeviNormalizerData.{v}) (n1 n2 : L.GF.Carrier)
    (hn1 : L.NF.mem n1) (hn2 : L.NF.mem n2) (hn12 : L.NF.mem (L.GF.mul n1 n2))
    (σ : RepObj (leviGroup L)) :
    Nonempty (RepIso (twistRep L (L.GF.mul n1 n2) hn12 σ)
      (twistRep L n1 hn1 (twistRep L n2 hn2 σ))) := by
  exact ⟨{
    toFun := fun v => v
    invFun := fun v => v
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    equivar := fun m v => by
      show σ.act ⟨L.GF.mul (L.GF.mul (L.GF.inv (L.GF.mul n1 n2)) m.1) (L.GF.mul n1 n2),
          (L.NF_norm_MF hn12 m.2).1⟩ v =
        σ.act ⟨L.GF.mul (L.GF.mul (L.GF.inv n2)
            (L.GF.mul (L.GF.mul (L.GF.inv n1) m.1) n1)) n2,
          (L.NF_norm_MF hn2 (L.NF_norm_MF hn1 m.2).1).1⟩ v
      apply rep_act1
      simp only [GroupObj.mul_assoc, GroupObj.one_mul, GroupObj.mul_one,
        GroupObj.inv_mul, GroupObj.mul_inv, g_inv_mul_cancel_left, g_mul_inv_cancel_left,
        g_inv_one, g_inv_inv, g_mul_inv_rev] }⟩

theorem part5.{v} (L : LeviNormalizerData.{v}) :
      (∀ n₁ n₂ hn₁ hn₂, L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁)) →
        ∀ σ, Nonempty (RepIso (twistRep L n₁ hn₁ σ) (twistRep L n₂ hn₂ σ))) ∧
      (∀ n hn, L.MF.mem n → ∀ σ, Nonempty (RepIso (twistRep L n hn σ) σ)) ∧
      (∀ n₁ n₂ hn₁ hn₂ hn₁₂ σ,
        Nonempty (RepIso (twistRep L (L.GF.mul n₁ n₂) hn₁₂ σ)
          (twistRep L n₁ hn₁ (twistRep L n₂ hn₂ σ)))) ∧
      (∀ (D : DualLeviData.{v}) (WD : GroupObj.{v}) (π : GrpHom WD D.Gamma)
         (LLC : RepObj (leviGroup L) → LParam D WD π)
         (w₁ w₂ : D.Ghat.Carrier) (n₁ n₂ : L.GF.Carrier)
         (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
         (σ : RepObj (leviGroup L)) (ψ₁ ψ₂ : LParam D WD π),
        (∀ σ₁ σ₂, Nonempty (RepIso σ₁ σ₂) → MhatConjugate (LLC σ₁) (LLC σ₂)) →
        SameWeyl D w₁ w₂ →
        L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁)) →
        (∀ x, ψ₁.toFun x = sdpConjLeft D.rho w₁ ((LLC σ).toFun x)) →
        (∀ x, ψ₂.toFun x = sdpConjLeft D.rho w₂ ((LLC σ).toFun x)) →
        MhatConjugate (LLC (twistRep L n₁ hn₁ σ)) ψ₁ →
        MhatConjugate (LLC (twistRep L n₂ hn₂ σ)) ψ₂ ∧
        (Nonempty (RepIso (twistRep L n₂ hn₂ σ) σ) → MhatConjugate (LLC σ) ψ₂) ∧
        ((∀ σ₁ σ₂, MhatConjugate (LLC σ₁) (LLC σ₂) → Nonempty (RepIso σ₁ σ₂)) →
          MhatConjugate (LLC σ) ψ₂ → Nonempty (RepIso (twistRep L n₂ hn₂ σ) σ))) := by
  refine ⟨fun n1 n2 hn1 hn2 hk σ => twist_iso L n1 n2 hn1 hn2 hk σ,
    fun n hn hnM σ => twist_triv L n hn hnM σ,
    fun n1 n2 hn1 hn2 hn12 σ => twist_mul L n1 n2 hn1 hn2 hn12 σ, ?_⟩
  intro D WD π LLC w1 w2 n1 n2 hn1 hn2 σ ψ1 ψ2 hLLC hsw hk hψ1 hψ2 h1
  have hψ : MhatConjugate ψ1 ψ2 := by
    refine ⟨D.Ghat.mul w2 (D.Ghat.inv w1), D.That_sub_Mhat hsw, fun x => ?_⟩
    rw [hψ2, hψ1, conj_conj, D.Ghat.mul_assoc, D.Ghat.inv_mul, D.Ghat.mul_one]
  have hA : MhatConjugate (LLC (twistRep L n2 hn2 σ)) ψ2 :=
    mc_trans _ _ _ (mc_symm _ _ (hLLC _ _ (twist_iso L n1 n2 hn1 hn2 hk σ)))
      (mc_trans _ _ _ h1 hψ)
  refine ⟨hA, fun hiso => ?_, fun hrefl hc => ?_⟩
  · exact mc_trans _ _ _ (mc_symm _ _ (hLLC _ _ hiso)) hA
  · exact hrefl _ _ (mc_trans _ _ _ hA (mc_symm _ _ hc))

end OMA.Aux_mo_453475

theorem OMA.solution : type_of% @OMA.S_mo_453475.main :=
  ⟨fun H Γ ρ => OMA.Aux_mo_453475.part1 H Γ ρ, fun D WD π => OMA.Aux_mo_453475.part2 D WD π,
    OMA.Aux_mo_453475.part3, OMA.Aux_mo_453475.part4, fun L => OMA.Aux_mo_453475.part5 L⟩
