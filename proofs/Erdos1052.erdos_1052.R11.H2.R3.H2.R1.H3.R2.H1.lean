import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R11.H2.R3.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R11.H2.R3.H2.R1.H3.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep
open Polynomial

noncomputable def val (n : ℕ) := (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs

lemma splitDvd {d n : ℕ} (hd : d ∣ n) (hlt : d < n) :
    (2 ^ d - 1) * val n ∣ 2 ^ n - 1 := by
  have h := eval_dvd (x := (2 : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩))
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
  have g (k : ℕ) : ((2 : ℤ) ^ k - 1).natAbs = 2 ^ k - 1 := by
    have e : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [← Int.natCast_inj, Int.natCast_natAbs, abs_of_nonneg (sub_nonneg.mpr e), Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))]
    norm_num
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, g, g] at h
  exact h

lemma growth (p : ℕ) (hp : 4 ≤ p) : 3 * p ≤ (2 : ℝ)^p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ, Nat.cast_succ]
    have : (4 : ℝ) ≤ p := by exact_mod_cast hp
    linarith

lemma large {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 2 ≤ m)
    (hn : 10 < m * p) : p < val (m * p) := by
  have hcast : eval (2 : ℝ) (cyclotomic (m*p) ℝ) ≤ (val (m*p) : ℝ) := by
    unfold val
    rw [Nat.cast_natAbs]
    convert! (cyclotomic.eval_apply (2 : ℤ) (m*p) (algebraMap ℤ ℝ)).trans_le
      (le_abs_self _) using 1; simp
  suffices (p : ℝ) < eval (2 : ℝ) (cyclotomic (m*p) ℝ) by
    exact_mod_cast this.trans_le hcast
  have hl := sub_one_pow_totient_lt_cyclotomic_eval hm
    (show (1 : ℝ) < 2 ^ p from one_lt_pow₀ (by norm_num) hp.ne_zero)
  rw [← expand_eval] at hl
  have ht := Nat.totient_pos.mpr (show 0 < m by omega)
  have hg : (p : ℝ) * 3 ^ m.totient ≤ ((2 : ℝ)^p - 1)^m.totient := by
    by_cases h : p = 3
    · subst p
      have he := Nat.totient_even (show 2 < m by omega)
      have ht2 : 2 ≤ m.totient := by obtain ⟨k,hk⟩ := he; omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht2
      rw [hk, pow_add, pow_add]
      norm_num
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 7) k
      linarith [show (0 : ℝ) ≤ 3^k by positivity]
    calc
      _ ≤ (p : ℝ)^m.totient * 3 ^ m.totient := by
        gcongr
        exact le_self_pow₀ (by exact_mod_cast hp.one_lt.le) ht.ne'
      _ ≤ _ := by
        rw [← mul_pow, mul_comm]
        exact pow_le_pow_left₀ (by positivity) (growth p (by omega)) _
  by_cases hd : p ∣ m
  · rw [cyclotomic_expand_eq_cyclotomic hp hd] at hl
    exact lt_of_le_of_lt ((le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))).trans hg) hl
  rw [cyclotomic_expand_eq_cyclotomic_mul hp hd, eval_mul] at hl
  have hu := cyclotomic_eval_le_add_one_pow_totient (by norm_num : (1 : ℝ) < 2) m
  norm_num at hu
  by_contra! h
  exact (hg.trans_lt hl).not_ge (mul_le_mul_of_nonneg_right h
    (by have := sub_one_pow_totient_lt_cyclotomic_eval hm (by norm_num : (1 : ℝ) < 2)
        norm_num at this
        linarith) |>.trans (mul_le_mul_of_nonneg_left hu (by positivity)))

lemma order {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ val n) :
    ¬ p ∣ 2 ∧ n / p ^ n.factorization p ∣ p - 1 ∧
    (2 : ZMod p) ^ (n / p ^ n.factorization p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : IsRoot (cyclotomic n (ZMod p)) (2 : ZMod p) := by
    have e : (2 : ZMod p) = Int.castRingHom (ZMod p) 2 := by simp
    rw [IsRoot.def, ← map_cyclotomic_int, eval_map, e, eval₂_hom,
      Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.mp
    exact_mod_cast hd
  have h2 : ¬ p ∣ 2 := by
    apply hp.coprime_iff_not_dvd.mp
    exact (coprime_of_root_cyclotomic hn (a := 2) (by simpa using hr) : Nat.Coprime 2 p).symm
  let : NeZero ((n / p ^ n.factorization p : ℕ) : ZMod p) :=
    NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hn.ne')
  have ht := Nat.ordProj_mul_ordCompl_eq_self n p
  have hprim := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP
    (m := n / p ^ n.factorization p) (k := n.factorization p) (p := p)
    (μ := (2 : ZMod p))).mp (by rwa [ht])
  refine ⟨h2, ?_, hprim.pow_eq_one⟩
  rw [hprim.eq_orderOf]
  apply ZMod.orderOf_dvd_card_sub_one
  exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp h2)

lemma simple {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ val n)
    (hpn : p ∣ n) : ¬ p * p ∣ val n := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,_,he⟩ := order hn hp hd
  let d := n / p
  have hdp : d * p = n := Nat.div_mul_cancel hpn
  have hdpos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hm : n / p ^ n.factorization p ∣ d := by
    apply (Nat.dvd_div_iff_mul_dvd hpn).mpr
    exact (mul_dvd_mul_right (dvd_pow_self p (hp.factorization_pos_of_dvd hn.ne' hpn).ne') _).trans
      (Nat.ordProj_mul_ordCompl_eq_self n p).dvd
  have hx := Nat.one_lt_pow hdpos.ne' (by decide : 1 < (2 : ℕ))
  have hs : p ∣ 2 ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx.le, Nat.cast_pow, Nat.cast_one]
    obtain ⟨k,hk⟩ := hm
    rw [hk, pow_mul]
    norm_num [he]
  have hl := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by rintro rfl; exact h2 dvd_rfl))
    hx hs (fun h => h2 (hp.dvd_of_dvd_pow h)) hp.ne_zero
  rw [one_pow, ← pow_mul, hdp, padicValNat.self hp.one_lt] at hl
  intro h
  have hdvd := (mul_dvd_mul_left (2 ^ d - 1) h).trans
    (splitDvd (show d ∣ n from ⟨p,hdp.symm⟩) (Nat.div_lt_self hn hp.one_lt))
  have hz := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn.ne' (by decide : 1 < (2 : ℕ)))
  have hb : padicValNat p (2 ^ d - 1) + 2 ≤ padicValNat p (2 ^ n - 1) := by
    apply (padicValNat_dvd_iff_le hz).mp
    rw [pow_add, pow_two]
    exact (mul_dvd_mul_right ((padicValNat_dvd_iff_le
      (Nat.sub_ne_zero_of_lt hx)).mpr le_rfl) _).trans hdvd
  omega

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1_H3_R2.H1 := by
  intro a ha
  let n := 2 * a
  have hn : 0 < n := by unfold n; omega
  have hv : 1 < val n := by
    simpa [val] using Polynomial.sub_one_lt_natAbs_cyclotomic_eval
      (show 1 < n by unfold n; omega) (by decide : (2 : ℕ) ≠ 1)
  have hc : val n ∣ 1 + 2 ^ a := by
    have h := splitDvd (show a ∣ n from dvd_mul_left _ _) (by unfold n; omega)
    have hx := Nat.one_lt_pow (show a ≠ 0 by omega) (by decide : 1 < (2 : ℕ))
    have he : 2 ^ n - 1 = (2 ^ a - 1) * (1 + 2 ^ a) := by
      unfold n
      rw [mul_comm 2 a, pow_mul]
      have hy : 1 ≤ (2 ^ a : ℕ) ^ 2 := one_le_pow₀ hx.le
      zify [hx.le, hy]
      ring
    rw [he] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h
  by_contra hno
  have bad (q : ℕ) (hq : q.Prime) (hd : q ∣ val n) : q ∣ n := by
    by_contra h
    have ht := (order hn hq hd).2.1
    rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero, Nat.div_one] at ht
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) ht
    exact hno ⟨q,hq,by unfold n at this; omega,hd.trans hc⟩
  let p := (val n).minFac
  have hp : p.Prime := Nat.minFac_prime hv.ne'
  have hd : p ∣ val n := Nat.minFac_dvd _
  have hpn := bad p hp hd
  obtain ⟨h2,ht,_⟩ := order hn hp hd
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! h
    exact h2 (by rw [show p = 2 by omega])
  have he := Nat.div_mul_cancel hpn
  have hm : 2 ≤ n / p := by
    have hpa := (hp.dvd_mul.mp (show p ∣ 2 * a from hpn)).resolve_left h2
    have := Nat.le_of_dvd (show 0 < a by omega) hpa
    have hdpos := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
    by_contra! h
    rw [show n / p = 1 by omega, one_mul] at he
    unfold n at he
    omega
  have hbig := large hp hp3 hm (by rw [he]; unfold n; omega)
  rw [he] at hbig
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show val n / p ≠ 1 by
    intro e
    have eq := Nat.div_mul_cancel hd
    rw [e,one_mul] at eq
    omega)
  have hpr := (Nat.dvd_div_iff_mul_dvd hd).mp hrd
  have hrval := (dvd_mul_left r p).trans hpr
  have hne : r ≠ p := by rintro rfl; exact simple hn hp hd hpn hpr
  have hrn := bad r hr hrval
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hrn
  rcases hr.dvd_mul.mp hrn with h | h
  · exact hne ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h) |>.resolve_left hr.ne_one)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (h.trans ht)
  have hmin : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrval
  omega
