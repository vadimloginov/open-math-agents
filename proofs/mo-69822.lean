import OMAStatements.S_mo_69822
import Mathlib

-- Problem: mo-69822
-- Upstream: https://mathoverflow.net/questions/69822
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial Complex
open scoped ComplexConjugate
open OMA.S_mo_69822

namespace OMA.Aux_mo_69822

lemma line (P : ℂ[X]) (r : ℝ) (hr : 0 < r) (s x : ℂ)
    (hx : r * x + s ≠ x)
    (h : ∀ z : ℂ, P.eval (r * z + s) = r * P.eval z + s) :
    ∃ m c : ℂ, ∀ z : ℂ, P.eval z = m * z + c := by
  let t (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, r ^ i
  have ht (n : ℕ) : t (n+1) = r * t n + 1 := by
    simp [t, Finset.sum_range_succ', pow_succ', Finset.mul_sum]
  have hm : StrictMono t := strictMono_nat_of_lt_succ fun n => by
    simp [t, Finset.sum_range_succ, pow_pos hr]
  let d : ℂ := r * x + s - x
  let e : ℂ := r * P.eval x + s - P.eval x
  have hd : d ≠ 0 := sub_ne_zero.mpr hx
  let u (n : ℕ) := x + (t n : ℂ) * d
  have hu : Function.Injective u := by
    intro i j hij
    exact hm.injective (Complex.ofReal_injective (mul_right_cancel₀ hd
      (add_left_cancel (show x + (t i : ℂ) * d = x + (t j : ℂ) * d from hij))))
  have he (n : ℕ) : P.eval (u n) = P.eval x + (t n : ℂ) * e := by
    induction n with
    | zero => simp [u, t]
    | succ n ih =>
      have hh : u (n+1) = r * u n + s := by
        simp only [u, ht, ofReal_add, ofReal_mul, ofReal_one, d]
        ring
      rw [hh, h, ih, ht, ofReal_add, ofReal_mul, ofReal_one]
      unfold e
      ring
  have hp : P = C (e / d) * X + C (P.eval x - e / d * x) := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective hu).mono
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, he, eval_add, eval_mul, eval_C, eval_X]
    unfold u
    field_simp
    ring
  refine ⟨e / d, P.eval x - e / d * x, fun z => ?_⟩
  exact (congrArg (eval z) hp).trans (by simp)

lemma ae (P : ℂ[X]) (a b z : ℂ) :
    (affineConj a b P).eval z = a * P.eval (a⁻¹ * (z - b)) + b := by
  simp [affineConj, eval_comp]

lemma realCoeffs (P : ℂ[X]) (h : ∀ z : ℂ, P.eval (conj z) = conj (P.eval z)) :
    ∀ k, (P.coeff k).im = 0 := by
  have hp : P = conjPoly P := by
    apply Polynomial.funext
    intro z
    rw [conjPoly, eval_map, ← conj_conj z, eval₂_at_apply, h]
  intro k
  have hh := congrArg (fun Q : ℂ[X] => (Q.coeff k).im) hp
  simp [conjPoly] at hh
  linarith

lemma descent (P : ℂ[X]) (a b : ℂ) (ha : a ≠ 0)
    (hp : conjPoly P = affineConj a b P) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ k, ((affineConj α β P).coeff k).im = 0 := by
  have H (z : ℂ) : P.eval (conj (a*z+b)) = conj (a * P.eval z + b) := by
    have hh := congrArg (eval (a*z+b)) hp
    rw [conjPoly, eval_map, ae, add_sub_cancel_right, inv_mul_cancel_left₀ ha,
      ← conj_conj (a*z+b), eval₂_at_apply] at hh
    simpa only [conj_conj] using congrArg (starRingEnd ℂ) hh
  let s := conj a * b + conj b
  have hs (z : ℂ) : P.eval (↑(normSq a) * z + s) = ↑(normSq a) * P.eval z + s := by
    have h := H (conj (a*z+b))
    rw [H z] at h
    simp only [map_add, map_mul, conj_conj] at h
    rw [← Complex.mul_conj]
    unfold s
    convert h using 1
    · congr 1
      ring
    · ring
  by_cases hf : ∀ z : ℂ, ↑(normSq a) * z + s = z
  · have hb : conj a * b + conj b = 0 := by simpa [s] using hf 0
    have hn : a * conj a = 1 := by
      rw [Complex.mul_conj]
      simpa [s, hb] using hf 1
    obtain ⟨α, hnz, hα⟩ : ∃ α : ℂ, α ≠ 0 ∧ conj α * a = α := by
      by_cases h : 1 + a = 0
      · refine ⟨I, I_ne_zero, ?_⟩
        rw [show a = -1 by linear_combination h]
        simp
      · refine ⟨1+a, h, ?_⟩
        rw [map_add, map_one]
        linear_combination hn
    let β := conj α * b / 2
    have hβ : β - conj β = conj α * b := by
      simp only [β, map_div₀, map_mul, conj_conj, map_ofNat]
      have hh := congrArg (starRingEnd ℂ) hα
      rw [map_mul, conj_conj] at hh
      linear_combination -α / 2 * hb + b / 2 * hh
    refine ⟨α, β, hnz, realCoeffs _ fun z => ?_⟩
    let x := α⁻¹ * (z - β)
    have hz : α * x = z - β := mul_inv_cancel_left₀ hnz _
    have hi : α⁻¹ * (conj z - β) = conj (a*x+b) := by
      apply_fun (starRingEnd ℂ) using (starRingEnd ℂ).injective
      rw [conj_conj, map_mul, map_inv₀, map_sub, conj_conj,
        mul_comm (conj α)⁻¹, ← div_eq_mul_inv, div_eq_iff (show conj α ≠ 0 by simpa using hnz)]
      linear_combination -hz + hβ - x * hα
    rw [ae, ae, hi, H, map_add, map_mul, map_add, map_mul]
    apply_fun (starRingEnd ℂ) using (starRingEnd ℂ).injective
    simp only [map_add, map_mul, conj_conj]
    change _ = α * P.eval x + β
    linear_combination P.eval x * hα - hβ
  · push Not at hf
    obtain ⟨x,hx⟩ := hf
    obtain ⟨m,c,hc⟩ := line P _ (Complex.normSq_pos.mpr ha) s x hx hs
    have hm : conj m = m := by
      have h₁ := H 1
      have h₀ := H 0
      simp only [hc, map_add, map_mul, map_one, map_zero] at h₁ h₀
      apply mul_left_cancel₀ (show conj a ≠ 0 by simpa using ha)
      linear_combination h₀ - h₁
    obtain ⟨α,hα,hr⟩ : ∃ α : ℂ, α ≠ 0 ∧ conj (α*c) = α*c := by
      by_cases h : c = 0
      · exact ⟨1, one_ne_zero, by simp [h]⟩
      exact ⟨c⁻¹, inv_ne_zero h, by simp [h]⟩
    refine ⟨α,0,hα,realCoeffs _ fun z => ?_⟩
    have h (w : ℂ) : (affineConj α 0 P).eval w = m*w + α*c := by
      rw [ae, hc, sub_zero, add_zero, mul_add, mul_left_comm α m, mul_inv_cancel_left₀ hα]
    rw [h, h, map_add, hr, map_mul, hm]

lemma vanish (x c : ℂ) (h : x = -(c * conj c) * x) : x = 0 := by
  rw [Complex.mul_conj] at h
  have hn : (↑(normSq c) + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (show normSq c + 1 ≠ 0 by linarith [Complex.normSq_nonneg c])
  apply mul_left_cancel₀ hn
  linear_combination h

lemma rc (d : ℕ) (P : ℂ[X]) (k : ℕ) :
    (revNeg d P).coeff k = if k ≤ d then (-1 : ℂ)^(d-k) * P.coeff (d-k) else 0 := by
  simp [revNeg, coeff_smul, coeff_X_pow]

lemma ac (d : ℕ) (P : ℂ[X]) (k : ℕ) :
    (antipodalPartner d P).coeff k =
    if k ≤ d then (-1 : ℂ)^(k+1) * conj (P.coeff (d-k)) else 0 := by
  simp [antipodalPartner, coeff_smul, coeff_X_pow]

lemma re (d : ℕ) (P : ℂ[X]) (hp : P.natDegree ≤ d) (z : ℂ) (hz : z ≠ 0) :
    (revNeg d P).eval z = z^d * P.eval (-z⁻¹) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Finset.sum_range_reflect,
    Finset.mul_sum]
  simp only [revNeg, eval_finsetSum, eval_smul, eval_pow, eval_X, smul_eq_mul,
    Nat.succ_sub_one]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [neg_eq_neg_one_mul (z⁻¹), mul_pow, inv_pow,
    show z^d = z^(d-i) * z^i by rw [← pow_add, Nat.sub_add_cancel hi']]
  field_simp

lemma oddPair (d : ℕ) (P : ℂ[X]) (hd : d % 2 = 1) (hp : P.natDegree ≤ d) :
    conjPoly (antipodalPartner d P) = revNeg d P ∧
    conjPoly P = -revNeg d (antipodalPartner d P) := by
  constructor
  · ext k
    rw [conjPoly, coeff_map, ac, rc]
    split
    · simp only [map_mul, map_pow, map_neg, map_one, conj_conj]
      rw [neg_one_pow_eq_pow_mod_two (k+1), neg_one_pow_eq_pow_mod_two (d-k),
        show (k+1)%2 = (d-k)%2 by omega]
    · exact map_zero _
  · ext k
    rw [conjPoly, coeff_map, coeff_neg, rc]
    split
    · next hk =>
        rw [ac, if_pos (Nat.sub_le _ _), Nat.sub_sub_self hk, ← mul_assoc, ← pow_add,
          neg_one_pow_eq_pow_mod_two, show ((d-k)+(d-k+1))%2 = 1 by omega]
        ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, neg_zero]

lemma evenPair (d : ℕ) (P Q : ℂ[X]) (c : ℂ) (hd : d % 2 = 0)
    (hq : conjPoly Q = C c * revNeg d P)
    (hp : conjPoly P = C (-c) * revNeg d Q) : P = 0 ∧ Q = 0 := by
  have hP : P = 0 := by
    ext k
    have h := congrArg (fun R : ℂ[X] => R.coeff k) hp
    simp only [conjPoly, coeff_map, coeff_C_mul, rc] at h
    have hh := congrArg (starRingEnd ℂ) h
    rw [conj_conj] at hh
    rw [coeff_zero]
    split at hh
    · next hk =>
        have g := congrArg (fun R : ℂ[X] => R.coeff (d-k)) hq
        simp only [conjPoly, coeff_map, coeff_C_mul, rc, if_pos (Nat.sub_le d k),
          Nat.sub_sub_self hk] at g
        rw [map_mul, map_neg, map_mul, map_pow, map_neg, map_one, g] at hh
        apply vanish _ c
        refine hh.trans ?_
        have ht : (-1 : ℂ)^(d-k) * (-1)^k = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hk, neg_one_pow_eq_pow_mod_two, hd, pow_zero]
        linear_combination -conj c * c * P.coeff k * ht
    · simpa using hh
  refine ⟨hP, ?_⟩
  ext k
  have h := congrArg (fun R : ℂ[X] => R.coeff k) hq
  simpa [conjPoly, coeff_map, coeff_C_mul, rc, hP] using h

lemma obstruction (A : Units (Matrix (Fin 2) (Fin 2) ℂ)) (c : ℂ)
    (h : A.1 = c • (A.1.map (starRingEnd ℂ) * antipodalMat)) : False := by
  apply A.ne_zero
  ext i j
  have hh (k : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i k) h
  have h₀ := hh 0
  have h₁ := hh 1
  simp [antipodalMat, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  have hz : A.1 i 0 = 0 := by
    apply vanish _ c
    refine h₀.trans ?_
    rw [h₁]
    simp
    ring
  fin_cases j
  · exact hz
  · simpa [hz] using h₁

end OMA.Aux_mo_69822

open OMA.Aux_mo_69822

theorem OMA.solution : type_of% @OMA.S_mo_69822.main := by
  refine ⟨⟨?_, ?_, ?_, obstruction⟩, fun P a b _ => descent P a b, ?_, evenPair⟩
  · intro z
    simp [mobius]
  · intro c A z hc
    simp only [mobius, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_add]
    exact mul_div_mul_left _ _ hc
  · intro A B z hz
    simp only [mobius, Matrix.mul_apply, Fin.sum_univ_two, ← mul_div_assoc,
      div_add' _ _ _ hz]
    rw [div_div_div_cancel_right₀ hz]
    congr 1 <;> ring
  · intro d P hd hp Q
    obtain ⟨h₁,h₂⟩ := oddPair d P hd hp
    refine ⟨h₁, h₂, ?_⟩
    intro z hz _ _
    have hq : Q.natDegree ≤ d := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [show Q = antipodalPartner d P from rfl, ac, if_neg (by omega)]
    change conjPoly P = -revNeg d Q at h₂
    change conjPoly Q = revNeg d P at h₁
    rw [h₁, h₂, eval_neg, re d Q hq z hz, re d P hp z hz, neg_div,
      mul_div_mul_left _ _ (pow_ne_zero d hz)]
    simp [mobius, antipodalMat, div_eq_mul_inv]
