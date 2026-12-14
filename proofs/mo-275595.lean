import OMAStatements.S_mo_275595
import Mathlib

-- Problem: mo-275595
-- Upstream: https://mathoverflow.net/questions/275595
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_275595
open OMA.S_mo_275595
open Complex
open Real (pi)
open scoped ComplexConjugate

lemma base (t : ℝ) (ht : t ≠ 0) :
    ‖Gamma (t * I)‖ ^ 2 = pi / (t * Real.sinh (pi*t)) := by
  have hn := mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero
  apply ofReal_injective
  rw [← normSq_eq_norm_sq, ← mul_conj, ← Gamma_conj, map_mul, conj_ofReal, conj_I,
    mul_neg, ofReal_div, ofReal_mul, ofReal_sinh, ofReal_mul]
  apply mul_right_cancel₀ (neg_ne_zero.mpr hn)
  rw [mul_assoc, mul_comm (Gamma (-(t*I))), ← Gamma_add_one _ (neg_ne_zero.mpr hn),
    add_comm, ← sub_eq_add_neg, Gamma_mul_Gamma_one_sub, ← mul_assoc, sin_mul_I]
  have hs := ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht))
  rw [ofReal_sinh, ofReal_mul] at hs
  have ht' := ofReal_ne_zero.mpr ht
  field_simp
  ring_nf
  simp [I_sq]

lemma half (t : ℝ) :
    ‖Gamma (((1/2 : ℝ) : ℂ) + t * I)‖ ^ 2 = pi / Real.cosh (pi*t) := by
  apply ofReal_injective
  rw [← normSq_eq_norm_sq, ← mul_conj, ← Gamma_conj, map_add, map_mul, conj_ofReal,
    conj_ofReal, conj_I, ofReal_div pi, ofReal_cosh, ofReal_mul]
  push_cast
  rw [show (1:ℂ)/2 + t * -I = 1 - (1/2 + t * I) by ring,
    Gamma_mul_Gamma_one_sub, mul_add, show (pi:ℂ)*(1/2) = pi/2 by ring,
    ← mul_assoc, sin_add, sin_pi_div_two, cos_pi_div_two, cos_mul_I]
  ring

lemma step (x t : ℝ) (ht : t ≠ 0) (n : ℕ) :
    ‖Gamma (((n : ℝ) + x : ℝ) + (t : ℂ)*I)‖ ^ 2 =
    ‖Gamma ((x:ℂ) + t*I)‖ ^ 2 * ∏ j ∈ Finset.range n, (t^2 + ((j:ℝ)+x)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z : ℂ := (((n : ℝ) + x : ℝ) : ℂ) + t*I
    have hz : z ≠ 0 := by
      intro h
      exact ht (by simpa [z] using congrArg Complex.im h)
    have he : ‖z‖^2 = t^2 + ((n:ℝ)+x)^2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp [z]
      ring
    rw [show ((((n+1 : ℕ) : ℝ) + x : ℝ) : ℂ) + t*I = z + 1 by
          unfold z; push_cast; ring, Gamma_add_one _ hz, norm_mul, mul_pow, he,
          Finset.prod_range_succ, ← mul_assoc, ← ih]
    exact mul_comm _ _

lemma ratios :
    (∀ (m : ℕ) (t : ℝ), 1 ≤ m → t ≠ 0 →
      ‖Complex.Gamma (((m - 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
        ∏ j ∈ Finset.range (m - 1), (t ^ 2 + (j : ℝ) ^ 2) ∧
      ‖Complex.Gamma ((((m : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
        t * Real.tanh (Real.pi * t) *
          ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2) ∧
      ‖Complex.Gamma ((m : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
        t * (Real.tanh (Real.pi * t))⁻¹ *
          ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1) ^ 2)) := by
  rintro (_|n) t hm ht
  · omega
  have h0 := step 0 t ht n
  simp only [add_zero, ofReal_zero, zero_add, ofReal_natCast] at h0
  have h1 := step 1 t ht n
  rw [← Nat.cast_succ, ofReal_natCast, ofReal_one, add_comm (1:ℂ),
    Gamma_add_one _ (mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero),
    norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1
  have hs := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht)
  have hc := (Real.cosh_pos (pi*t)).ne'
  have hp := Real.pi_ne_zero
  rw [Nat.add_sub_cancel, h0, show ((n+1 : ℕ) : ℝ) - 1/2 = n + 1/2 by push_cast; ring,
    step _ _ ht, h1, half, base t ht, Real.tanh_eq_sinh_div_cosh]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  simp [mul_comm]

variable {m : ℕ}

lemma bp (i : Fin (m-1)) : 0 < rhoB m i := by
  have h : (1:ℝ) ≤ ((m-1-i.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m-1-i.val by omega)
  unfold rhoB
  linarith

lemma dp (i : Fin (m-1)) : 0 ≤ rhoD m i := Nat.cast_nonneg _

lemma bd {i j : Fin (m-1)} (h : i < j) : rhoB m j < rhoB m i := by
  unfold rhoB
  apply sub_lt_sub_right
  exact_mod_cast (show m-1-j.val < m-1-i.val by omega)

lemma dd {i j : Fin (m-1)} (h : i < j) : rhoD m j < rhoD m i := by
  unfold rhoD
  exact_mod_cast (show m-2-j.val < m-2-i.val by omega)

lemma diff {x y : ℝ} (h : |y| < x) : 0 < x^2-y^2 := by
  rw [sq_sub_sq]
  exact mul_pos (by linarith [(abs_lt.mp h).1]) (by linarith [(abs_lt.mp h).2])

lemma wb {a : Fin (m-1) → ℝ} (ha : IsDominantB m a) : 0 < weylDimB m a := by
  apply mul_pos (Finset.prod_pos fun i _ => div_pos (add_pos_of_nonneg_of_pos (ha.1 i) (bp i)) (bp i))
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  apply div_pos <;> apply diff
  · rw [abs_of_pos (add_pos_of_nonneg_of_pos (ha.1 j) (bp j))]
    exact add_lt_add_of_le_of_lt (ha.2 i j h) (bd h)
  · rw [abs_of_pos (bp j)]
    exact bd h

lemma wd {a : Fin (m-1) → ℝ} (ha : IsDominantD m a) : 0 < weylDimD m a := by
  unfold weylDimD
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  apply div_pos <;> apply diff
  · apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_of_nonneg (dp j)]
    exact add_lt_add_of_le_of_lt (ha i j h) (dd h)
  · rw [abs_of_nonneg (dp j)]
    exact dd h

lemma unitProd (r : Fin (m-1) → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : StrictAnti r) :
    (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (r i ^ 2 - r j ^ 2) / (r i ^ 2 - r j ^ 2)) = 1 := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => div_self (diff ?_).ne'
  rw [abs_of_nonneg (hr j)]
  exact hd (Finset.mem_filter.mp hj).2

lemma bz (m : ℕ) : weylDimB m (fun _ => 0) = 1 := by
  simp only [weylDimB, zero_add, unitProd (rhoB m) (fun i => (bp i).le) (fun _ _ h => bd h), mul_one]
  exact Finset.prod_eq_one fun i _ => div_self (bp i).ne'

lemma dz (m : ℕ) : weylDimD m (fun _ => 0) = 1 := by
  simp only [weylDimD, zero_add]
  exact unitProd _ dp (fun _ _ h => dd h)

lemma revD (m : ℕ) (f : ℝ → ℝ) :
    (∏ i, f (rhoD m i)) = ∏ j ∈ Finset.range (m-1), f j := by
  rw [← Finset.prod_range_reflect, ← Fin.prod_univ_eq_prod_range]
  rfl

lemma revB (m : ℕ) (x t : ℝ) :
    (∏ i, (t^2 + (x + rhoB m i)^2)) =
      ∏ j ∈ Finset.range (m-1), (t^2 + ((j:ℝ)+(x+1/2))^2) := by
  rw [← revD m (fun y => t^2 + (y+(x+1/2))^2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold rhoB rhoD
  rw [show m-1-i.val = m-2-i.val+1 by omega, Nat.cast_add, Nat.cast_one]
  ring

lemma denom (n : ℕ) :
    pi ^ (((n+1 : ℕ) : ℝ)-1/2) * Real.Gamma (((n+1 : ℕ) : ℝ)-1/2) =
    pi^(n+1) * ∏ j ∈ Finset.range n, ((j:ℝ)+1/2) := by
  induction n with
  | zero =>
    norm_num
    rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      Real.mul_self_sqrt Real.pi_pos.le]
  | succ n ih =>
    have h : 0 < ((n+1 : ℕ) : ℝ)-1/2 := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
    rw [Nat.cast_add_one, add_sub_right_comm, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.Gamma_add_one h.ne', Finset.prod_range_succ, pow_succ pi n.succ]
    push_cast at ih ⊢
    rw [Nat.succ_eq_add_one]
    linear_combination pi * ((n:ℝ)+1/2) * ih

end OMA.Aux_mo_275595
open OMA.Aux_mo_275595 OMA.S_mo_275595
open Real (pi)

theorem OMA.solution : type_of% @OMA.S_mo_275595.main := by
  refine ⟨ratios, ?_, ⟨fun _ _ => wb, fun _ _ => wd, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro m t hm ht
    obtain ⟨h0,h1,h2⟩ := ratios m t hm ht
    refine ⟨?_, ?_, ?_⟩
    · rw [plancherelEven, bz, revB, zero_add, mul_comm (pi^m * _), ← div_div _ (‖_‖^2)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h1]
      ring
    · rw [plancherelEven, revB, add_halves, mul_comm (pi^m * _), ← div_div _ (‖_‖^2),
        mul_div_assoc _ _ (‖_‖^2), h2]
      simp only [↓reduceIte]
      ring
    · rw [plancherelOdd, dz, mul_comm (pi^(_ : ℝ) * _), ← div_div _ (‖_‖^2), h0,
        ← revD m (fun y => t^2+y^2)]
      simp [div_eq_mul_inv, mul_comm]
  · intro m b a t hm ha ht
    have hg := Real.Gamma_pos_of_pos (show 0 < (m:ℝ) by exact_mod_cast hm)
    have hw := wb ha
    have hh : 0 < Real.tanh (pi*t) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)) (Real.cosh_pos _)
    unfold plancherelEven
    refine mul_pos (mul_pos ?_ (by positivity)) (Finset.prod_pos fun i _ => by positivity)
    split <;> positivity
  · intro m b a t
    cases b <;> simp [plancherelEven, Real.tanh_neg, neg_div]
  · intro m a t hm ha ht
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hg := Real.Gamma_pos_of_pos (show 0 < (m:ℝ)-1/2 by linarith)
    unfold plancherelOdd
    exact mul_pos (div_pos (wd ha) (by positivity)) (Finset.prod_pos fun i _ => by positivity)
  · intro m a t
    simp [plancherelOdd]
  · intro m a t a'
    have h (i : Fin (m-1)) : (a' i + rhoD m i)^2 = (a i + rhoD m i)^2 := by
      unfold a'
      split
      · simp [rhoD, show m-2-i.val = 0 by omega]
      · rfl
    simp only [plancherelOdd, weylDimD, h, and_self]
  · intro a t
    constructor <;> norm_num [plancherelEven, weylDimB] <;> ring
  · intro a t
    unfold plancherelOdd
    rw [denom 1]
    simp only [weylDimD, Finset.prod_filter]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Finset.prod_range_succ, Fin.lt_def, rhoD]
    norm_num
    ring_nf
    simp
  · intro a t
    unfold plancherelOdd
    rw [denom 2]
    simp only [weylDimD, Finset.prod_filter]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Finset.prod_range_succ, Fin.lt_def, rhoD]
    norm_num
    ring_nf
  · intro a t
    unfold plancherelOdd
    rw [denom 3]
    simp only [weylDimD, Finset.prod_filter]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Finset.prod_range_succ, Fin.lt_def, rhoD]
    norm_num
    ring
