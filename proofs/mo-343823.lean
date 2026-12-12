import OMAStatements.S_mo_343823
import Mathlib

-- Problem: mo-343823
-- Upstream: https://mathoverflow.net/questions/343823
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial OMA.S_mo_343823

namespace OMA.Aux_mo_343823

variable {R : Type} [CommRing R]

lemma binom (d k : ℕ) :
    ((1 - X : R[X]) ^ d).coeff k = (-1 : R)^k * (d.choose k : R) := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [coeff_one]
  | succ d ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

lemma lead (d : ℕ) :
    codimFiltration 2 (hypClass (R := R) d - (d : R) • X) := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  interval_cases k <;> simp [hypClass, coeff_sub, binom, coeff_one, coeff_X, coeff_smul]

lemma combine {p q : ℕ} {y z : R[X]} {a b : R}
    (hy : X^(p+1) ∣ y - a • X^p) (hz : X^(q+1) ∣ z - b • X^q) :
    k0Eq (p+q) (y*z) ((a*b) • X^(p+q)) := by
  obtain ⟨u, hu⟩ := hy
  obtain ⟨v, hv⟩ := hz
  rw [sub_eq_iff_eq_add.mp hu, sub_eq_iff_eq_add.mp hv]
  refine ⟨X*u*v + C b*u + C a*v, ?_⟩
  simp only [← C_mul', map_mul, pow_add, pow_one]
  ring

lemma prodLead (n : ℕ) (d : Fin n → ℕ) :
    k0Eq n (∏ i, hypClass (R := R) (d i)) ((∏ i, (d i : R)) • X^n) := by
  induction n with
  | zero => simp [k0Eq]
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_comm, mul_comm (d 0 : R)]
    apply combine (ih (fun i => d i.succ))
    simpa only [pow_one, codimFiltration] using (lead (R := R) (d 0))

lemma eqChar (n : ℕ) (p q : ℤ[X]) (h : k0Eq n p q) :
    eulerChar n p = eulerChar n q := by
  apply Finset.sum_congr rfl
  intro i hi
  exact sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp h i (Finset.mem_range.mp hi))

lemma telescope (n : ℕ) (p : ℤ[X]) :
    eulerChar n (p * (1-X)) = p.coeff n := by
  induction n with
  | zero => simp [eulerChar, mul_sub]
  | succ n ih =>
    unfold eulerChar at *
    rw [Finset.sum_range_succ, ih, mul_sub, mul_one, coeff_sub, coeff_mul_X]
    ring

lemma chi (n d : ℕ) :
    eulerChar n ((1-X)^(d+1)) = (-1 : ℤ)^n * (d.choose n : ℤ) := by
  rw [pow_succ, telescope, binom]

lemma bez (n : ℕ) (d : Fin n → ℕ) :
    eulerChar n (∏ i, hypClass (R := ℤ) (d i)) = ∏ i, (d i : ℤ) := by
  rw [eqChar _ _ _ (prodLead n d)]
  simp only [eulerChar, coeff_smul, coeff_X_pow]
  simp

end OMA.Aux_mo_343823

open OMA.Aux_mo_343823

theorem OMA.solution : type_of% @OMA.S_mo_343823.main := by
  refine ⟨⟨fun d => lead d, fun n d => prodLead n d⟩, ?_,
    ⟨eqChar, bez, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro R _ n p q hn y z u v a b hy hu hz hv
    subst n y z
    apply combine
    · simpa only [add_sub_cancel_left, codimFiltration] using hu
    · simpa only [add_sub_cancel_left, codimFiltration] using hv
  · intro n m hm hmn
    cases m with
    | zero => omega
    | succ m => simp [chi, Nat.choose_eq_zero_of_lt (show m < n by omega)]
  · intro n
    simp [chi]
  · intro n d hd
    cases d with
    | zero => omega
    | succ d =>
      unfold hypClass eulerChar
      simp only [coeff_sub, Finset.sum_sub_distrib]
      rw [show ∑ k ∈ Finset.range (n+1), ((1-X : ℤ[X])^(d+1)).coeff k = _ from chi n d]
      simp [coeff_one]
  · intro n d hd h
    have he := eqChar _ _ _ h
    rw [bez] at he
    have hp : 0 < ∏ i, (d i : ℤ) := Finset.prod_pos fun i _ => by exact_mod_cast hd i
    exact hp.ne' (by simpa [eulerChar] using he)
  · intro m hm
    refine ⟨fun x y h => mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) h,
      ZMod.intCast_surjective, fun x => ?_⟩
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_def]
    exact exists_congr fun _ => eq_comm
  · intro m hm
    have : Fact (1 < m) := ⟨hm⟩
    exact zero_ne_one
  · intro G _ φ hadd ht r ms
    induction ms with
    | nil => simp
    | cons m ms ih =>
      intro h
      have hz : φ (0, [m]) = 0 := add_left_cancel ((ht m (h m (by simp))).symm.trans (add_zero _).symm)
      simpa [hz, ih (fun i hi => h i (by simp [hi]))] using hadd 0 r [m] ms
