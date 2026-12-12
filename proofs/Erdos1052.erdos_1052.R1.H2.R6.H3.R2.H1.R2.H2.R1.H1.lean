import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R6.H3.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R6.H3.R2.H1.R2.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep
open Polynomial

noncomputable def val (n : ℕ) := eval (2 : ℤ) (cyclotomic n ℤ)

lemma cast_val (n : ℕ) : (val n : ℝ) = eval 2 (cyclotomic n ℝ) := by
  simpa [val] using (cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom ℝ)).symm

lemma big (n : ℕ) (hn : 2 ≤ n) : 1 < val n := by
  have h := sub_one_pow_totient_lt_cyclotomic_eval hn (show (1 : ℝ) < 2 by norm_num)
  rw [← cast_val] at h
  norm_num at h
  exact_mod_cast h

lemma growth (p : ℕ) (hp : 4 ≤ p) : 3 * (p : ℝ) ≤ 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ, Nat.cast_succ]
    have : (4 : ℝ) ≤ p := by exact_mod_cast hp
    linarith

lemma larger {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 2 ≤ m)
    (hn : 6 < m * p) : (p : ℤ) < val (m * p) := by
  have ht := Nat.totient_pos.mpr (show 0 < m by omega)
  have hbound : (p : ℝ) * 3 ^ m.totient ≤ (2 ^ p - 1 : ℝ) ^ m.totient := by
    by_cases h : p = 3
    · subst p
      have he := Nat.totient_even (show 2 < m by omega)
      have ht2 : 2 ≤ m.totient := by obtain ⟨k,hk⟩ := he; omega
      norm_num
      generalize m.totient = t at ht2 ⊢
      induction t, ht2 using Nat.le_induction with
      | base => norm_num
      | succ k _ ih =>
        rw [pow_succ, pow_succ]
        nlinarith [show (0 : ℝ) < 3 ^ k by positivity]
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    calc
      _ ≤ (p : ℝ) ^ m.totient * 3 ^ m.totient := by
        gcongr
        exact le_self_pow₀ hp' ht.ne'
      _ = (3 * (p : ℝ)) ^ m.totient := by rw [mul_pow, mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (growth p (by omega)) _
  have hx := hbound.trans_lt (sub_one_pow_totient_lt_cyclotomic_eval hm
    (show (1 : ℝ) < 2 ^ p from one_lt_pow₀ (by norm_num) hp.ne_zero))
  rw [← expand_eval] at hx
  have hy : eval (2 : ℝ) (cyclotomic m ℝ) ≤ 3 ^ m.totient := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using cyclotomic_eval_le_add_one_pow_totient (show (1 : ℝ) < 2 by norm_num) m
  have hz : (1 : ℝ) < val m := by exact_mod_cast big m hm
  rw [← cast_val] at hy
  suffices (p : ℝ) < val (m * p) by exact_mod_cast this
  by_cases hd : p ∣ m
  · rw [cyclotomic_expand_eq_cyclotomic hp hd, ← cast_val] at hx
    exact lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) (hz.le.trans hy)) hx
  rw [cyclotomic_expand_eq_cyclotomic_mul hp hd, eval_mul, ← cast_val, ← cast_val] at hx
  exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg p)).trans_lt hx)
    (by linarith)

lemma divides {m n : ℕ} (hm : 0 < m) (hd : m ∣ n) (hlt : m < n) :
    val n ∣ ((2 : ℤ) ^ n - 1) / (2 ^ m - 1) := by
  have h := eval_dvd (x := (2 : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩))
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
  obtain ⟨k,hk⟩ := h
  rw [hk, mul_assoc, Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr
    (one_lt_pow₀ (by norm_num) hm.ne').ne')]
  exact dvd_mul_right _ _

lemma simple {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (ho : Odd p)
    (hd : (p : ℤ) ∣ 2 ^ m - 1) : ¬ (p : ℤ) ^ 2 ∣ val (m * p) := by
  have hx : ¬ (p : ℤ) ∣ (2 : ℤ) ^ m := by
    intro h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_of_dvd_one (by simpa using dvd_sub h hd))
  have hg := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hp) ho hd hx
  have h := divides hm (dvd_mul_right m p) (by nlinarith [hp.one_lt])
  rw [pow_mul, ← one_pow p (M := ℤ), ← geom_sum₂_mul, one_pow,
    Int.mul_ediv_cancel _ (sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) hm.ne').ne')] at h
  intro he
  have hh := pow_dvd_iff_le_emultiplicity.mp (he.trans h)
  rw [hg] at hh
  norm_num at hh

lemma bad {n p : ℕ} (hn : 6 < n) (hp : p.Prime) (hd : (p : ℤ) ∣ val n)
    (hb : ¬ n ∣ p - 1) :
    p ∣ n ∧ (∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) ∧
    (p : ℤ) < val n ∧ ¬ (p : ℤ) ^ 2 ∣ val n := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : IsRoot (cyclotomic n (ZMod p)) 2 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    have e := cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom (ZMod p))
    simp only [Int.coe_castRingHom, Int.cast_ofNat] at e
    exact e.trans h
  obtain ⟨k,d,hdp,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have : NeZero (d : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff d p).mp hdp⟩
  rw [he] at hr
  have hroot := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hr
  have hd0 : d ≠ 0 := fun h => hdp (h ▸ dvd_zero p)
  have hz := hroot.ne_zero hd0
  have hp2 : p ≠ 2 := by
    intro h
    apply hz
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mpr (by rw [h])
  have hd1 : d ≠ 1 := by
    intro h
    have hh := hroot.pow_eq_one
    rw [h, pow_one] at hh
    exact one_ne_zero (α := ZMod p) (by linear_combination hh)
  have hdp' := hroot.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one hz)
  cases k with
  | zero => simp [he, hdp'] at hb
  | succ k =>
    let m := d * p ^ k
    have hm : 2 ≤ m := (show 2 ≤ d by omega).trans
      (Nat.le_mul_of_pos_right d (pow_pos hp.pos _))
    have hen : n = m * p := by rw [he, pow_succ]; unfold m; ring
    refine ⟨hen.symm ▸ dvd_mul_left p m, ?_, ?_, ?_⟩
    · intro q hq hqn
      rw [he] at hqn
      rcases hq.dvd_mul.mp hqn with h|h
      · exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h)
      · have := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) (h.trans hdp')
        omega
    · rw [hen]
      exact larger hp (by have := hp.two_le; omega) hm (hen ▸ hn)
    · rw [hen]
      apply simple (by omega) hp (hp.odd_of_ne_two hp2)
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      simp [m, pow_mul, hroot.pow_eq_one]

lemma primeDiv {z : ℤ} (hz : 1 < z) : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ z := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : z.natAbs ≠ 1)
  exact ⟨p,hp,Int.natAbs_dvd_natAbs.mp (by simpa using hd)⟩

lemma good {n : ℕ} (hn : 6 < n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ val n ∧ n ∣ p - 1 := by
  obtain ⟨p,hp,hd⟩ := primeDiv (big n (by omega))
  by_cases h : n ∣ p - 1
  · exact ⟨p,hp,hd,h⟩
  obtain ⟨hpn,hmax,hlt,hsq⟩ := bad hn hp hd h
  obtain ⟨z,hz⟩ := hd
  rw [hz] at hlt
  have hz1 : 1 < z := by
    by_contra! hle
    exact hlt.not_ge (by simpa using mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg p))
  obtain ⟨q,hq,hqz⟩ := primeDiv hz1
  have hqd : (q : ℤ) ∣ val n := hz.symm ▸ hqz.trans (dvd_mul_left z (p : ℤ))
  refine ⟨q,hq,hqd,?_⟩
  by_contra hqbad
  obtain ⟨hqn,hmax',_⟩ := bad hn hq hqd hqbad
  have he := le_antisymm (hmax q hq hqn) (hmax' p hp hpn)
  subst q
  apply hsq
  rw [hz, sq]
  exact mul_dvd_mul_left _ hqz

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1.H1 := by
  intro a ha
  obtain ⟨p,hp,hd,ho⟩ := good (show 6 < a + a by omega)
  have h := divides (by omega : 0 < a) (dvd_add (dvd_refl a) (dvd_refl a))
    (by omega : a < a + a)
  have he : (2 : ℤ) ^ (a + a) - 1 = (2 ^ a + 1) * (2 ^ a - 1) := by
    rw [pow_add]
    ring
  rw [he, Int.mul_ediv_cancel _ (sub_ne_zero.mpr
    (one_lt_pow₀ (by norm_num) (by omega : a ≠ 0)).ne')] at h
  refine ⟨p,hp,?_,(dvd_add (dvd_refl a) (dvd_refl a)).trans ho⟩
  exact_mod_cast hd.trans h
