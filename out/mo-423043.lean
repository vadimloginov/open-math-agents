import OMAStatements.S_mo_423043
import Mathlib
-- ID: mo-423043
-- UTC: 2026-12-25T15:46:28Z
-- SHA: 4d635927d0ee7a57c7fdfa1f51a7064272ab8422
-- Model: GPT-6

open OMA.S_mo_423043
open LaurentPolynomial Polynomial
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_423043.main := by
  refine ⟨?_, ?_, ?_⟩
  · have ht (p : ℤ[X]) : toBorel ℤ (toLaurent p) = (↑(taylor 1 p) : PowerSeries ℤ) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq, Polynomial.coe_add]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial]
        rw [map_mul, toLaurent_C, toLaurent_X_pow, map_mul, toBorel, LaurentPolynomial.eval₂_C, eval₂_T_n,
          taylor_apply, mul_comp, C_comp, pow_comp, X_comp, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
          Polynomial.coe_C, map_one, add_comm]
        rfl
    have hi : Function.Injective (toBorel ℤ) := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      obtain ⟨n,p,hp⟩ := exists_T_pow f
      have h := ht p
      rw [hp, map_mul, hf, zero_mul] at h
      have hz : p = 0 := taylor_injective 1 (Polynomial.coe_injective ℤ (by simpa using h.symm))
      rw [hz, map_zero] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_right (isUnit_T _).ne_zero
    refine ⟨hi, ?_, ?_⟩
    · intro hs
      have : Countable (LaurentPolynomial ℤ) := AddMonoidAlgebra.coeff_injective.countable
      have : Countable (PowerSeries ℤ) := hs.countable
      obtain ⟨f,hf⟩ := exists_surjective_nat (PowerSeries ℤ)
      obtain ⟨i,hi'⟩ := hf (PowerSeries.mk (fun j => PowerSeries.coeff j (f j) + 1))
      have ht' := congrArg (PowerSeries.coeff i) hi'
      rw [PowerSeries.coeff_mk] at ht'
      omega
    · intro f
      have hc (a : ℤ) : toBorel ℤ (LaurentPolynomial.C a) = PowerSeries.C a :=
        eval₂_C _ _ _
      exact exists_congr fun a => by rw [← hc, hi.eq_iff]
  · have neg (n : ℤ) : Associated (euler ℂ n) (euler ℂ (-n)) := by
      refine ⟨(-(isUnit_T (R := ℂ) (-n)).unit), ?_⟩
      change (T n - 1) * (-T (-n)) = T (-n) - (1 : LaurentPolynomial ℂ)
      rw [mul_neg, sub_mul, ← T_add, add_neg_cancel, T_zero, one_mul, neg_sub]
    constructor
    · have pos (n : ℕ) (hn : n ≠ 0) :
          Associated (toBorel ℂ (euler ℂ n)) PowerSeries.X := by
        let z := (1 + PowerSeries.X : PowerSeries ℂ)
        have hu : IsUnit (∑ i ∈ Finset.range n, z ^ i) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]
          simp only [map_sum, map_pow, z, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
        have he : toBorel ℂ (euler ℂ n) = z ^ n - 1 := by
          rw [euler, map_sub, map_one, toBorel, eval₂_T_n]
          rfl
        rw [he, ← geom_sum_mul z, show z - 1 = PowerSeries.X by simp [z], mul_comm]
        exact (associated_mul_unit_right _ _ hu).symm
      rintro (n|n) hn
      · exact pos n (by rintro rfl; exact hn rfl)
      · rw [Int.negSucc_eq]
        exact Associated.trans (Associated.map (toBorel ℂ) (neg (↑(n+1 : ℕ))).symm) (pos (n+1) (by omega))
    · have aux (m n : ℤ) (h : Associated (euler ℂ m) (euler ℂ n)) : m ∣ n := by
        by_cases hm : m = 0
        · subst m
          have he : T n = (1 : LaurentPolynomial ℂ) := by
            apply sub_eq_zero.mp
            exact h.eq_zero_iff.mp (by simp [euler])
          have hd := congrArg LaurentPolynomial.degree he
          rw [degree_T, ← T_zero, degree_T] at hd
          exact (show n = 0 by simpa using hd) ▸ dvd_rfl
        let u := Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / m.natAbs))
        have hr : IsPrimitiveRoot (u.val) m.natAbs := Complex.isPrimitiveRoot_exp _ (by omega)
        have he (k : ℤ) : LaurentPolynomial.eval₂ (RingHom.id ℂ) u (euler ℂ k) = 0 ↔ m ∣ k := by
          rw [euler, map_sub, map_one, eval₂_T, Units.val_zpow_eq_zpow_val, sub_eq_zero,
            hr.zpow_eq_one_iff_dvd, Int.natCast_natAbs, abs_dvd]
        exact (he n).mp ((h.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) u)).eq_zero_iff.mp
          ((he m).mpr (dvd_refl _)))
      intro m n
      constructor
      · intro h
        exact Int.associated_iff.mp (associated_of_dvd_dvd (aux m n h) (aux n m h.symm))
      · rintro (rfl|rfl)
        · exact Associated.refl _
        · exact (neg _).symm

  · intro n hn
    let F : ℤ[X] := X ^ n - 1
    let q := AdjoinRoot.mk F
    have hq (p : ℤ[X]) : q p = 0 ↔ F ∣ p := AdjoinRoot.mk_eq_zero
    have hi : augmentation n = Ideal.span {q (X - 1)} := by
      simp [augmentation, q, F, AdjoinRoot.mk_X]
    rw [AdicCompletion.of_injective_iff]
    constructor
    · intro h
      by_contra! hbad
      have he : eval 1 (cyclotomic n ℤ) = 1 := by
        apply eval_one_cyclotomic_not_prime_pow
        intro p hp k hk
        cases k with
        | zero => exact hbad.1 (by simpa using hk.symm)
        | succ k => exact hbad.2 ((isPrimePow_nat_iff n).mpr ⟨p, _, hp, Nat.succ_pos _, hk⟩)
      obtain ⟨g,hg⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
      have hg0 : g ≠ 0 := by
        intro hz
        have h0 := congrArg (eval (0 : ℤ)) hg
        simp [hz, hn.ne'] at h0
      have hm : q (1 - cyclotomic n ℤ) ∈ augmentation n := by
        rw [hi, Ideal.mem_span_singleton]
        apply _root_.map_dvd
        rw [← Polynomial.C_1 (R := ℤ), dvd_iff_isRoot]
        simp [IsRoot, he]
      have hx : q g ∈ ⨅ i : ℕ, augmentation n ^ i • (⊤ : Submodule (RepCyclic n) (RepCyclic n)) := by
        apply ((augmentation n).mem_iInf_smul_pow_eq_bot_iff _).mpr
        refine ⟨⟨_, hm⟩, ?_⟩
        change q (1 - cyclotomic n ℤ) * q g = q g
        rw [← map_mul, sub_mul, one_mul, ← hg, map_sub, (hq F).mpr dvd_rfl, sub_zero]
      have hz := h.haus (q g) (fun i => by
        rw [SModEq.zero]
        exact (Submodule.mem_iInf _).mp hx i)
      have hd := (hq g).mp hz
      change X ^ n - 1 ∣ g at hd
      rw [hg] at hd
      exact (cyclotomic.irreducible hn).not_isUnit (isUnit_of_dvd_one
        ((mul_dvd_mul_iff_right hg0).mp (by simpa using hd : cyclotomic n ℤ * g ∣ 1 * g)))
    · intro h
      constructor
      intro x hx
      simp only [SModEq.zero] at hx
      obtain ⟨r, hr⟩ := ((augmentation n).mem_iInf_smul_pow_eq_bot_iff x).mp
        ((Submodule.mem_iInf _).mpr hx)
      generalize hrx : (r : RepCyclic n) = u
      have hm : u ∈ augmentation n := hrx ▸ r.property
      rw [hi, Ideal.mem_span_singleton] at hm
      obtain ⟨y,hy⟩ := hm
      obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
      obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
      let D : ℤ[X] := 1 - (X - 1) * p
      have hd : F ∣ D * g := by
        rw [← hq, map_mul]
        change (r : RepCyclic n) * q g = q g at hr
        rw [hrx] at hr
        rw [hy] at hr
        unfold D
        rw [map_sub, map_one, map_mul, sub_mul, one_mul, hr, sub_self]
      apply (hq g).mpr
      apply IsRelPrime.dvd_of_dvd_mul_left _ hd
      unfold F
      rw [← prod_cyclotomic_eq_X_pow_sub_one hn]
      apply IsRelPrime.prod_left
      intro i hi'
      have hid := (Nat.mem_divisors.mp hi').1
      rw [(cyclotomic.irreducible (Nat.pos_of_mem_divisors hi')).isRelPrime_iff_not_dvd]
      intro hdiv
      have ht := _root_.map_dvd (evalRingHom (1 : ℤ)) hdiv
      change eval 1 (cyclotomic i ℤ) ∣ eval 1 D at ht
      have he : eval 1 D = 1 := by simp [D]
      rw [he] at ht
      by_cases hi1 : i = 1
      · simp [hi1, cyclotomic_one] at ht
      have hip : IsPrimePow i := by
        rcases h with rfl|h
        · exact (hi1 (Nat.eq_one_of_dvd_one hid)).elim
        exact h.dvd hid hi1
      obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff i).mp hip
      have : Fact p.Prime := ⟨hp⟩
      cases k with
      | zero => omega
      | succ k =>
        rw [eval_one_cyclotomic_prime_pow] at ht
        exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast ht))

