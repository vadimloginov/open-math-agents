import OMAStatements.S_mo_12340
import Mathlib

-- Problem: mo-12340
-- Upstream: https://mathoverflow.net/questions/12340
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H12340
open OMA.S_mo_12340

theorem fs_neg : ∀ {n : Nat} (f g : Fin n → Int), (∀ i, f i = - g i) → finSum f = - finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ =
      -(finSum (fun i : Fin n => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [fs_neg _ (fun i : Fin n => g i.castSucc) (fun i => h _), h]; omega

theorem fs_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show finSum (fun i : Fin n => f i.castSucc + g i.castSucc) + (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩) =
      (finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩) + (finSum (fun i : Fin n => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [fs_add (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc)]; omega

theorem fs_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) : finSum f = finSum g := by
  rw [funext h]

theorem fs_zero {m : Nat} : finSum (fun _ : Fin m => (0:Int)) = 0 := by
  have := fs_neg (fun _ : Fin m => (0:Int)) (fun _ => 0) (fun _ => by omega)
  omega

theorem fs_comm : ∀ {n m : Nat} (f : Fin n → Fin m → Int),
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, m, f => by
    show (0:Int) = finSum (fun j : Fin m => (0:Int))
    rw [fs_zero]
  | n + 1, m, f => by
    show finSum (fun i : Fin n => finSum (fun j => f i.castSucc j)) + finSum (fun j => f ⟨n, Nat.lt_succ_self n⟩ j) =
      finSum (fun j => finSum (fun i : Fin n => f i.castSucc j) + f ⟨n, Nat.lt_succ_self n⟩ j)
    rw [fs_add, fs_comm]

theorem add_zero' (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) : B.add x B.zero = x := by
  rw [B.add_comm, B.zero_add]

theorem add_neg' (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) : B.add x (B.neg x) = B.zero := by
  rw [B.add_comm, B.add_left_neg]

theorem rcancel (B : DolbeaultBicomplex) {p q : Nat} {x y a : B.Form p q}
    (h : B.add x a = B.add y a) : x = y := by
  have h2 := congrArg (fun z => B.add z (B.neg a)) h
  rw [B.add_assoc, B.add_assoc, add_neg', add_zero', add_zero'] at h2
  exact h2

theorem neg_eq (B : DolbeaultBicomplex) {p q : Nat} {a b : B.Form p q}
    (h : B.add a b = B.zero) : a = B.neg b :=
  rcancel B (a := b) (by rw [h, B.add_left_neg])

theorem neg_neg' (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) : B.neg (B.neg x) = x :=
  (neg_eq B (add_neg' B x)).symm

theorem neg_zero' (B : DolbeaultBicomplex) {p q : Nat} : B.neg (B.zero : B.Form p q) = B.zero :=
  (neg_eq B (B.zero_add B.zero)).symm

theorem del_zero (B : DolbeaultBicomplex) {p q : Nat} : B.del (B.zero : B.Form p q) = B.zero :=
  rcancel B (a := B.del (B.zero : B.Form p q)) (by rw [← B.del_add]; simp only [B.zero_add])

theorem dbar_zero (B : DolbeaultBicomplex) {p q : Nat} : B.dbar (B.zero : B.Form p q) = B.zero :=
  rcancel B (a := B.dbar (B.zero : B.Form p q)) (by rw [← B.dbar_add]; simp only [B.zero_add])

theorem del_neg (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) : B.del (B.neg x) = B.neg (B.del x) :=
  rcancel B (a := B.del x) (by rw [← B.del_add, B.add_left_neg, B.add_left_neg, del_zero])

theorem dbar_neg (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) : B.dbar (B.neg x) = B.neg (B.dbar x) :=
  rcancel B (a := B.dbar x) (by rw [← B.dbar_add, B.add_left_neg, B.add_left_neg, dbar_zero])

theorem DD2 (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) :
    B.del (B.dbar x) = B.neg (B.dbar (B.del x)) := neg_eq B (B.anticomm x)

theorem DD (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) :
    B.dbar (B.del x) = B.neg (B.del (B.dbar x)) := neg_eq B (by rw [B.add_comm]; exact B.anticomm x)

theorem add_neg_iff (B : DolbeaultBicomplex) {p q : Nat} (a b : B.Form p q) :
    B.add a (B.neg b) = B.zero ↔ b = a := by
  constructor
  · intro h; rw [neg_eq B h, neg_neg']
  · intro h; rw [h, add_neg']

theorem bub (n m : Nat) (σ : SkewForm n) (B₁ B₂ : Fin m → Fin n → Fin n → Int) (p q : Fin m) :
    bubbleContract σ B₁ B₂ p q = -bubbleContract σ B₂ B₁ p q := by
  unfold bubbleContract
  rw [fs_comm]
  refine fs_neg _ _ (fun a1 => fs_neg _ _ (fun b1 => ?_))
  rw [fs_comm]
  refine fs_neg _ _ (fun a2 => fs_neg _ _ (fun b2 => ?_))
  rw [σ.skew b1 a1, σ.skew b2 a2]
  grind

theorem p1 : Pillar1ThetaSymplecticContraction := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m σ Φ₁ Φ₂ p q
    unfold thetaContract
    refine fs_neg _ _ (fun a1 => fs_neg _ _ (fun b1 => ?_))
    refine fs_neg _ _ (fun a2 => fs_neg _ _ (fun b2 => ?_))
    refine fs_neg _ _ (fun a3 => fs_neg _ _ (fun b3 => ?_))
    grind
  · intro n m σ Φ₁ Φ₂ p q
    unfold thetaContract
    rw [fs_comm]
    refine fs_congr _ _ (fun a1 => fs_congr _ _ (fun b1 => ?_))
    rw [fs_comm]
    refine fs_congr _ _ (fun a2 => fs_congr _ _ (fun b2 => ?_))
    rw [fs_comm]
    refine fs_congr _ _ (fun a3 => fs_congr _ _ (fun b3 => ?_))
    rw [σ.skew b1 a1, σ.skew b2 a2, σ.skew b3 a3]
    grind
  · intro n m σ B₁ B₂ p q
    exact bub n m σ B₁ B₂ p q
  · intro n m σ B p q
    have := bub n m σ B B p q
    omega
  · refine ⟨fun p i j k =>
      if p.val = 0 ∧ i.val = 0 ∧ j.val = 0 ∧ k.val = 0 then 1
      else if p.val = 1 ∧ i.val = 1 ∧ j.val = 1 ∧ k.val = 1 then 1 else 0, ?_, ?_⟩
    · unfold IsSym3; decide +kernel
    · decide +kernel

theorem shift (B : DolbeaultBicomplex) (P : ThetaPairing B) (Φ : P.Curv1)
    (hΦ : P.dbar1 Φ = P.c2Zero) (Ψ : P.Curv0) :
    rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ)) =
      B.add (rwThetaForm P Φ) (B.dbar (rwTransgression P Ψ Φ)) := by
  unfold rwThetaForm rwTransgression
  rw [B.dbar_add, B.dbar_add, P.dbar_pair01, P.dbar_pair01, hΦ, P.dbar1_dbar0,
    P.pair02_zero_right, add_zero', add_zero', P.pair11_add_left,
    P.pair11_symm Φ (P.c1Add Φ (P.dbar0 Ψ)),
    P.pair11_symm (P.dbar0 Ψ) (P.c1Add Φ (P.dbar0 Ψ)),
    P.pair11_add_left, P.pair11_add_left, P.pair11_symm Φ (P.dbar0 Ψ)]
  simp only [B.add_assoc]

theorem p2 : Pillar2RozanskyWittenGaugeInvariance := by
  intro B P Φ hΦ
  refine ⟨?_, fun Ψ => ⟨?_, shift B P Φ hΦ Ψ⟩⟩
  · unfold rwThetaForm
    rw [P.dbar_pair11, hΦ, P.pair12_zero_right, neg_zero', B.zero_add]
  · rw [P.dbar1_add, hΦ, P.dbar1_dbar0, P.c2ZeroAdd]

theorem rep_iff (B : DolbeaultBicomplex) (ω : B.Form 0 2) (hω : B.dbar ω = B.zero) :
    HasDClosedRep B ω ↔ IsDelDbarExact12 B (B.del ω) := by
  constructor
  · rintro ⟨η, h1, _⟩
    rw [B.del_add] at h1
    refine ⟨B.neg η, ?_⟩
    rw [dbar_neg, del_neg]
    exact (neg_eq B h1).symm
  · rintro ⟨η, h⟩
    refine ⟨B.neg η, ?_, ?_⟩
    · rw [B.del_add, dbar_neg, del_neg, h, add_neg']
    · rw [B.dbar_add, hω, B.dbar_sq, B.zero_add]

theorem dd_iff (B : DolbeaultBicomplex) (α : B.Form 1 2) :
    IsDelDbarExact12 B α ↔ ∃ η : B.Form 0 1, B.dbar (B.del η) = α := by
  constructor
  · rintro ⟨η, h⟩
    exact ⟨B.neg η, by rw [del_neg, dbar_neg, DD, neg_neg', h]⟩
  · rintro ⟨η, h⟩
    exact ⟨B.neg η, by rw [dbar_neg, del_neg, DD2, neg_neg', h]⟩

theorem dbar_exact_of (B : DolbeaultBicomplex) (α : B.Form 1 2) (h : IsDelDbarExact12 B α) :
    IsDbarExact12 B α := by
  obtain ⟨η, h⟩ := (dd_iff B α).1 h
  exact ⟨B.del η, h⟩

theorem p3 : Pillar3DClosedObstructionTheory := by
  intro B
  have c2 : ∀ ω : B.Form 0 2, B.dbar ω = B.zero → B.dbar (B.del ω) = B.zero := by
    intro ω hω
    rw [DD, hω, del_zero, neg_zero']
  refine ⟨fun ω hω => ⟨rep_iff B ω hω, c2 ω hω, ?_, ?_, dd_iff B _⟩, ?_⟩
  · intro η
    refine ⟨B.neg (B.del η), ?_⟩
    rw [dbar_neg, DD, neg_neg', B.del_add, B.add_comm (B.del ω), B.add_assoc, add_neg', add_zero']
  · intro h
    exact dbar_exact_of B _ ((rep_iff B ω hω).1 h)
  · intro hL ω hω
    have h := hL (B.del ω) (c2 ω hω) ⟨ω, rfl⟩
    exact ⟨(rep_iff B ω hω).2 h, dbar_exact_of B _ h⟩

theorem p4 : Pillar4ConcreteObstructionWitnesses := by
  refine ⟨⟨(1:Int), rfl, ?_, ?_⟩, ⟨(1:Int), rfl, ⟨(1:Int), rfl⟩, ?_⟩, ?_, ((1:Int), (1:Int)), rfl, ?_, ?_, ?_⟩
  · rintro ⟨γ, h⟩
    have h' : (0:Int) = 1 := h
    omega
  · rintro ⟨η, h1, _⟩
    have h' : (1:Int) + 0 = 0 := h1
    omega
  · rintro ⟨η, h1, _⟩
    have h' : (1:Int) + 0 = 0 := h1
    omega
  · rintro α _ ⟨β, hβ⟩
    refine ⟨((0:Int), β.2), ?_⟩
    rw [← hβ]
    rfl
  · intro η h
    have h' : ((0:Int), η.2) = ((1:Int), (1:Int)) := h
    have := congrArg Prod.fst h'
    simp at this
  · rintro ⟨h1, _⟩
    have h' : ((0:Int), (1:Int)) = ((0:Int), (0:Int)) := h1
    have := congrArg Prod.snd h'
    simp at this
  · exact ⟨((0:Int), (-1:Int)), rfl, rfl⟩

theorem p5 : ∀ (B : DolbeaultBicomplex) (P : ThetaPairing B) (Φ : P.Curv1),
      P.dbar1 Φ = P.c2Zero →
      (∀ Ψ : P.Curv0,
        IsDClosed02 B (rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ))) ↔
        B.dbar (B.del (rwTransgression P Ψ Φ)) = B.del (rwThetaForm P Φ)) ∧
      (¬ IsDelDbarExact12 B (B.del (rwThetaForm P Φ)) →
        ¬ ∃ Ψ : P.Curv0, IsDClosed02 B (rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ)))) := by
  intro B P Φ hΦ
  have hω := (p2 B P Φ hΦ).1
  have key : ∀ Ψ : P.Curv0,
      IsDClosed02 B (rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ))) ↔
        B.dbar (B.del (rwTransgression P Ψ Φ)) = B.del (rwThetaForm P Φ) := by
    intro Ψ
    rw [shift B P Φ hΦ Ψ]
    unfold IsDClosed02
    rw [B.dbar_add, hω, B.dbar_sq, B.zero_add, B.del_add, DD2, add_neg_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  refine ⟨key, ?_⟩
  rintro hn ⟨Ψ, hc⟩
  apply hn
  exact (dd_iff B _).2 ⟨_, (key Ψ).1 hc⟩

end OMA.H12340

theorem OMA.solution : type_of% @OMA.S_mo_12340.main :=
  ⟨OMA.H12340.p1, OMA.H12340.p2, OMA.H12340.p3, OMA.H12340.p4, OMA.H12340.p5⟩
