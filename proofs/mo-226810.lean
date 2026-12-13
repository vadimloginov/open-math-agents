import OMAStatements.S_mo_226810
import Mathlib

-- Problem: mo-226810
-- Upstream: https://mathoverflow.net/questions/226810
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_226810
open LaurentPolynomial OMA.S_mo_226810

variable {k : Type} [CommRing k] [IsDomain k]

lemma monoUnit (u : (LaurentPolynomial k)ˣ) :
    ∃ (a : k) (n : ℤ), u.val = C a * T n := by
  obtain ⟨i,p,hp⟩ := exists_T_pow u.val
  obtain ⟨j,q,hq⟩ := exists_T_pow u.inv
  have he : p * q = Polynomial.X ^ (i+j) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add,
      mul_mul_mul_comm, u.val_inv, one_mul]
  obtain ⟨m,_,hm⟩ := (dvd_prime_pow Polynomial.prime_X (i+j)).mp
    (show p ∣ Polynomial.X ^ (i+j) from ⟨q, he.symm⟩)
  obtain ⟨v,hv⟩ := hm.symm
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨a, (m : ℤ) - i, ?_⟩
  rw [← hv, ← ha, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C] at hp
  rw [T_sub, ← mul_assoc, mul_comm (C a), hp, mul_assoc, ← T_add, add_neg_cancel,
    T_zero, mul_one]

lemma classify (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ)
    (h : IsAlgChar k ξ) :
    ∃! n : ℤ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ), ξ R x = x ^ n := by
  let t : (LaurentPolynomial k)ˣ :=
    ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero],
      by rw [← T_add, neg_add_cancel, T_zero]⟩
  obtain ⟨a,n,hn⟩ := monoUnit (ξ _ t)
  have he (R : Type) [CommRing R] [Algebra k R] (x : Rˣ) :
      (ξ R x).val = algebraMap k R a * (x ^ n).val := by
    let f : LaurentPolynomial k →ₐ[k] R :=
      { eval₂ (algebraMap k R) x with
        commutes' := fun r => by
          change eval₂ (algebraMap k R) x (algebraMap k _ r) = _
          rw [← C_eq_algebraMap, eval₂_C] }
    have ht : Units.map f.toMonoidHom t = x := by
      apply Units.ext
      change eval₂ (algebraMap k R) x (T 1) = _
      rw [eval₂_T, zpow_one]
    have e := h _ _ f t
    rw [ht] at e
    rw [e]
    change eval₂ (algebraMap k R) x (ξ _ t).val = _
    rw [hn, eval₂_C_mul_T]
  have ha : 1 = a := by simpa using he k 1
  have hall (R : Type) [CommRing R] [Algebra k R] (x : Rˣ) : ξ R x = x ^ n := by
    apply Units.ext
    rw [he, ← ha, map_one, one_mul]
  refine ⟨n,hall,?_⟩
  intro m hm
  have ht (z : ℤ) : (t ^ z).val = T z := by
    cases z with
    | ofNat b =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      change T 1 ^ b = _
      rw [T_pow, mul_one]
    | negSucc b =>
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      change T (-1) ^ (b+1) = _
      simp
  have eq := congrArg Units.val ((hm _ t).symm.trans (hall _ t))
  rw [ht,ht] at eq
  by_contra hne
  have hc := congrArg (fun p : LaurentPolynomial k => p.coeff n) eq
  simp [hne] at hc

lemma expOne (n : ℤ) (h : (2 : ℂ) ^ n = 2) : n = 1 := by
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  simpa only [norm_zpow, Complex.norm_ofNat, zpow_one] using congrArg norm h

end OMA.Aux_mo_226810

open OMA.Aux_mo_226810 OMA.S_mo_226810

theorem OMA.solution : type_of% @OMA.S_mo_226810.main := by
  refine ⟨?_, ?_, fun _ _ _ ξ h => classify ξ h, ?_, ?_⟩
  · intro k A _ _ _ ξ
    constructor
    · intro h
      refine ⟨ξ A (AlgHom.id k A), ?_, ?_⟩
      · intro R _ _ φ
        exact h A R φ (AlgHom.id k A)
      · intro u hu
        rw [hu]
        rfl
    · rintro ⟨u,hu,_⟩ R S _ _ _ _ f φ
      rw [hu, hu]
      rfl
  · intro k _ n R S _ _ _ _ f x
    exact (map_zpow (Units.map f.toMonoidHom) x n).symm
  · rintro ⟨ξ,h,hc⟩
    obtain ⟨n,hn,_⟩ := classify ξ h
    have e (x : ℂˣ) : starRingEnd ℂ x.val = x.val ^ n := by
      have ex := hn ℂ x
      rw [hc] at ex
      rw [← Units.val_zpow_eq_zpow_val, ← ex]
      rfl
    have h1 : n = 1 := expOne n (by
      simpa [map_ofNat] using (e (Units.mk0 2 (by norm_num))).symm)
    have hi := e (Units.mk0 Complex.I Complex.I_ne_zero)
    simp [h1] at hi
    have hi' := congrArg Complex.im hi
    norm_num at hi'
  · rintro ⟨ξ,h,hc⟩
    obtain ⟨n,hn,_⟩ := classify ξ h
    have e (x : ℝˣ) : (x.val : ℂ) ^ n = (|x.val| : ℝ) := by
      have ex := hc x
      rw [hn] at ex
      have ev := congrArg Units.val ex
      rw [Units.val_zpow_eq_zpow_val] at ev
      exact ev
    have h1 : n = 1 := expOne n (by
      simpa using e (Units.mk0 2 (by norm_num)))
    have hm := e (-1)
    norm_num [h1] at hm
