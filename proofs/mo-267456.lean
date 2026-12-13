import OMAStatements.S_mo_267456
import Mathlib

-- Problem: mo-267456
-- Upstream: https://mathoverflow.net/questions/267456
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_267456
namespace OMA.Aux_mo_267456

theorem diagonal {R G A U V W : Type} [CommRing R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W]
    {br : G → G → G} {κ : G → G → R} {m : A → A → A}
    {p q : A → A → R} {i j : R}
    {s : G → A → U → U} {t : G → A → V → V} {r : G → A → W → W}
    {F : U → V → W}
    (hs : IsAffineAction br κ m p i s) (ht : IsAffineAction br κ m q j t)
    (hr : ∀ x a u v, r x a (u + v) = r x a u + r x a v)
    (hf : IsBiLinear (R := R) F) (h : IsDiagEquiv s t r F)
    (x y : G) (a b : A) (u : U) (v : V) :
    r x a (r y b (F u v)) - r y b (r x a (F u v)) =
      r (br x y) (m a b) (F u v) + (i * κ x y * p a b + j * κ x y * q a b) • F u v := by
  obtain ⟨hl, hd, he, hg⟩ := hf
  have l := congrArg (fun z => F z v) (sub_eq_iff_eq_add.mp (hs.2 x y a b u))
  have d := congrArg (F u) (sub_eq_iff_eq_add.mp (ht.2 x y a b v))
  simp only [hl, he] at l
  simp only [hd, hg] at d
  unfold IsDiagEquiv at h
  simp only [h, hr, l, d, add_smul]
  abel

theorem pull {R G A O U : Type} [CommRing R] [AddCommGroup U] [Module R U]
    {br : G → G → G} {κ : G → G → R} {m : A → A → A} {n : O → O → O}
    {p : A → A → R} {i : R} {s : G → A → U → U} {e : O → A}
    (hm : IsAlgMulHom n m e) (hs : IsAffineAction br κ m p i s) :
    IsAffineAction br κ n (fun a b => p (e a) (e b)) i (fun x a => s x (e a)) := by
  refine ⟨fun x a => hs.1 x (e a), ?_⟩
  intro x y a b u
  dsimp only
  rw [hm a b]
  exact hs.2 x y _ _ u

theorem ward {R G : Type} [CommRing R] {br : G → G → G} {κ : G → G → R} :
    ∀ {O A₁ A₂ A₃ M₁ M₂ M₃ : Type}
        [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
        [Module R M₁] [Module R M₂] [Module R M₃]
        (omul : O → O → O)
        (amul₁ : A₁ → A₁ → A₁) (amul₂ : A₂ → A₂ → A₂) (amul₃ : A₃ → A₃ → A₃)
        (ω₁ : A₁ → A₁ → R) (ω₂ : A₂ → A₂ → R) (ω_inf : A₃ → A₃ → R)
        (e₁ : O → A₁) (e₂ : O → A₂) (e_inf : O → A₃)
        (k₁ k₂ k₃ : R)
        (ρ₁ : G → A₁ → M₁ → M₁) (ρ₂ : G → A₂ → M₂ → M₂) (ρ₃ : G → A₃ → M₃ → M₃)
        (Y : M₁ → M₂ → M₃),
        IsAlgMulHom omul amul₁ e₁ →
        IsAlgMulHom omul amul₂ e₂ →
        IsAlgMulHom omul amul₃ e_inf →
        IsAffineAction br κ amul₁ ω₁ k₁ ρ₁ →
        IsAffineAction br κ amul₂ ω₂ k₂ ρ₂ →
        IsAffineAction br κ amul₃ ω_inf k₃ ρ₃ →
        IsBiLinear (R := R) Y →
        IsWardEquiv e₁ e₂ e_inf ρ₁ ρ₂ ρ₃ Y →
        ∀ x y : G, ∀ f g : O, ∀ v₁ : M₁, ∀ v₂ : M₂,
          (κ x y * (k₃ * ω_inf (e_inf f) (e_inf g) -
            k₁ * ω₁ (e₁ f) (e₁ g) - k₂ * ω₂ (e₂ f) (e₂ g))) • Y v₁ v₂ = 0 := by
  intro O A B C U V W _ _ _ _ _ _ n m₁ m₂ m₃ p q w e d c i j k s t r F
    h₁ h₂ h₃ hs ht hr hf h x y a b u v
  have H := pull h₃ hr
  have E := diagonal (pull h₁ hs) (pull h₂ ht) H.1 hf h x y a b u v
  have L := add_left_cancel ((H.2 x y a b (F u v)).symm.trans E)
  rw [show κ x y * (k * w (c a) (c b) - i * p (e a) (e b) - j * q (d a) (d b)) =
    k * κ x y * w (c a) (c b) - (i * κ x y * p (e a) (e b) + j * κ x y * q (d a) (d b))
    by ring, sub_smul, L, sub_self]

end OMA.Aux_mo_267456
open OMA.Aux_mo_267456

theorem OMA.solution : type_of% @OMA.S_mo_267456.main := by
  intro R G _ br κ
  refine ⟨?_, ?_, ward, ?_, ?_, ?_⟩
  · intro A U V W _ _ _ _ _ _ m p i j k s t r F hs ht hr hf h
    have H := fun x y a b u v =>
      add_left_cancel ((hr.2 x y a b (F u v)).symm.trans
        (diagonal hs ht hr.1 hf h x y a b u v))
    constructor
    · intro x y a b u v
      rw [sub_mul, sub_mul, add_mul, add_mul, sub_smul, H, sub_self]
    · intro x y a b u v hp hv
      apply sub_eq_zero.mp
      apply hv
      have L := H x y a b u v
      simp only [mul_assoc, hp, mul_one, add_smul] at L
      rw [sub_smul, add_smul, L, sub_self]
  · intro A U V W _ _ _ _ _ _ m p i j s t r F hs ht hr hf h x y a b u v
    rw [add_mul, add_mul]
    exact diagonal hs ht hr hf h x y a b u v
  · intro O A B C U V W _ _ _ _ _ _ n m₁ m₂ m₃ p q w e d c i j k s t r F
      h₁ h₂ h₃ hs ht hr hf h ha hb hx hv
    obtain ⟨a,b,ap,aq,aw⟩ := ha
    obtain ⟨l,z,bp,bq,bw⟩ := hb
    obtain ⟨x,y,hxy⟩ := hx
    obtain ⟨u,v,hu⟩ := hv
    have H := ward n m₁ m₂ m₃ p q w e d c i j k s t r F h₁ h₂ h₃ hs ht hr hf h x y
    have L := hu _ (H a b u v)
    have D := hu _ (H l z u v)
    simp only [hxy, ap, aq, aw, one_mul, mul_one, mul_zero, sub_zero, sub_eq_zero] at L
    simp only [hxy, bp, bq, bw, one_mul, mul_one, mul_zero, sub_zero, sub_eq_zero] at D
    exact ⟨L.symm, D.symm, L.symm.trans D⟩
  · intro O A B C e d c p q w k h x y a b
    rw [h a b]
    ring
  · intro A O B C D U V W Z _ _ _ _ _ _ _ _ m ω n m₁ m₂ m₃ p q w e d c k i j
      s t r S T P F Y hs ht hr hf h hx hv h₁ h₂ h₃ hS hT hP hy hw ha hb hc
    obtain ⟨x,y,a,b,hxy⟩ := hx
    obtain ⟨u,v,hu⟩ := hv
    have L := add_left_cancel ((hr.2 x y a b (F u v)).symm.trans
      (diagonal hs ht hr.1 hf h x y a b u v))
    simp only [mul_assoc, hxy, mul_one, add_smul] at L
    have hi : i = k + k := by
      apply sub_eq_zero.mp
      apply hu
      rw [sub_smul, add_smul, L, sub_self]
    obtain ⟨f,g,ap,aq,aw⟩ := ha
    obtain ⟨l,z,hl⟩ := hb
    obtain ⟨u',v',hv'⟩ := hc
    have hj := hv' _ (ward n m₁ m₂ m₃ p q w e d c k k j S T P Y
      h₁ h₂ h₃ hS hT hP hy hw l z f g u' v')
    simp only [hl, ap, aq, aw, one_mul, mul_one, mul_zero, sub_zero, sub_eq_zero] at hj
    simp [hi, hj]
