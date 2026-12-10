import OMAStatements.S_mo_436469
import Mathlib

-- Problem: mo-436469
-- Upstream: https://mathoverflow.net/questions/436469
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_436469

open Polynomial Set
open scoped BigOperators

private theorem closePolynomial {x : ℝ} (hx₀ : 0 ≤ x) (hx₂ : x ≤ 2)
    {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ k ∧
      (∀ j, (P.coeff j).natAbs ≤ 4 ^ k * Q) ∧
      |P.eval₂ (Int.castRingHom ℝ) x| < 1 / (Q : ℝ) ^ k := by
  classical
  let m : ℕ := Q ^ k
  have hm : 0 < (m : ℝ) := by exact_mod_cast (pow_pos hQ k : 0 < m)
  let t (u : Fin k → Fin (Q + 1)) : ℝ :=
    ∑ i : Fin k, ((u i).val : ℝ) * x ^ (i.val + 1)
  let bin (u : Fin k → Fin (Q + 1)) : ℤ := ⌊(m : ℝ) * Int.fract (t u)⌋
  have hbin (u : Fin k → Fin (Q + 1)) :
      bin u ∈ Finset.Ico (0 : ℤ) (m : ℤ) := by
    refine Finset.mem_Ico.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg hm.le (Int.fract_nonneg _)),
      Int.floor_lt.mpr ?_⟩
    push_cast
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (t u)) hm
  have hcard : (Finset.Ico (0 : ℤ) (m : ℤ)).card <
      (Finset.univ : Finset (Fin k → Fin (Q + 1))).card := by
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast, Finset.card_univ, Fintype.card_pi]
    simpa [m] using pow_lt_pow_left₀ (Nat.lt_succ_self Q) (Nat.zero_le Q) (Nat.ne_of_gt hk)
  obtain ⟨u, _, v, _, huv, hbins⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := bin) fun u _ => hbin u
  let b : ℤ := ⌊t v⌋ - ⌊t u⌋
  let c (i : Fin k) : ℤ := ((u i).val : ℤ) - ((v i).val : ℤ)
  let a : Fin (k + 1) → ℤ := Fin.cases b c
  let P : Polynomial ℤ := ofFn (k + 1) a
  have hP : P ≠ 0 := by
    intro h
    apply huv
    funext i
    apply Fin.ext
    have hc : c i = 0 := by
      have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff (i.val + 1)) h
      simpa [P, a, ofFn_coeff_eq_val_of_lt _ (Nat.succ_lt_succ i.isLt)] using hcoeff
    have heq : ((u i).val : ℤ) = ((v i).val : ℤ) := sub_eq_zero.mp hc
    exact_mod_cast heq
  have ht (w : Fin k → Fin (Q + 1)) :
      0 ≤ t w ∧ t w ≤ (4 : ℝ) ^ k * (Q : ℝ) := by
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx₀ _)
    · have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      calc
        t w ≤ ∑ _ : Fin k, (Q : ℝ) * (2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ ?_ (pow_nonneg hx₀ _) (Nat.cast_nonneg _)
          · exact_mod_cast Nat.le_of_lt_succ (w i).isLt
          · exact (pow_le_pow_left₀ hx₀ hx₂ _).trans
              (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt i.isLt))
        _ = (k : ℝ) * ((Q : ℝ) * (2 : ℝ) ^ k) := by simp
        _ ≤ (2 : ℝ) ^ k * ((Q : ℝ) * (2 : ℝ) ^ k) := by gcongr
        _ = (4 : ℝ) ^ k * (Q : ℝ) := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  have hfloor (w : Fin k → Fin (Q + 1)) :
      0 ≤ (⌊t w⌋ : ℝ) ∧ (⌊t w⌋ : ℝ) ≤ (4 : ℝ) ^ k * (Q : ℝ) := by
    exact ⟨by exact_mod_cast Int.floor_nonneg.mpr (ht w).1,
      (Int.floor_le _).trans (ht w).2⟩
  have hb : b.natAbs ≤ 4 ^ k * Q := by
    have hb' : (b.natAbs : ℝ) ≤ (4 : ℝ) ^ k * (Q : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      change |((⌊t v⌋ - ⌊t u⌋ : ℤ) : ℝ)| ≤ _
      push_cast
      exact abs_le.mpr ⟨by linarith [(hfloor v).1, (hfloor u).2],
        by linarith [(hfloor v).2, (hfloor u).1]⟩
    exact_mod_cast hb'
  have hc (i : Fin k) : (c i).natAbs ≤ 4 ^ k * Q :=
    (Int.natAbs_coe_sub_coe_le_of_le
      (Nat.le_of_lt_succ (u i).isLt) (Nat.le_of_lt_succ (v i).isLt)).trans
      (Nat.le_mul_of_pos_left Q (by positivity))
  refine ⟨P, hP, Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos k) a), ?_, ?_⟩
  · intro j
    by_cases hj : j < k + 1
    · rw [show P = ofFn (k + 1) a from rfl, ofFn_coeff_eq_val_of_lt a hj]
      exact Fin.cases hb hc ⟨j, hj⟩
    · simp [P, ofFn_coeff_eq_zero_of_ge a (Nat.le_of_not_gt hj)]
  · have heval : P.eval₂ (Int.castRingHom ℝ) x = (b : ℝ) + (t u - t v) := by
      rw [show P = ofFn (k + 1) a from rfl, ofFn_eq_sum_monomial, eval₂_finsetSum,
        Fin.sum_univ_succ]
      simp only [eval₂_monomial, Int.coe_castRingHom, Fin.val_zero, pow_zero, mul_one]
      change (b : ℝ) + (∑ i : Fin k, (c i : ℝ) * x ^ (i.val + 1)) = _
      simp only [c, t, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    have herr : (b : ℝ) + (t u - t v) = Int.fract (t u) - Int.fract (t v) := by
      simp only [b, Int.fract, Int.cast_sub]
      ring
    have hsmall := Int.abs_sub_lt_one_of_floor_eq_floor hbins
    rw [heval, herr, ← Nat.cast_pow, lt_div_iff₀ hm]
    change |Int.fract (t u) - Int.fract (t v)| * (m : ℝ) < 1
    rw [mul_comm, ← abs_of_pos hm, ← abs_mul, mul_sub]
    exact hsmall

private theorem eval_ne_zero {x : ℝ} (hx : Transcendental ℤ x)
    {P : Polynomial ℤ} (hP : P ≠ 0) : P.eval₂ (Int.castRingHom ℝ) x ≠ 0 := by
  intro he
  apply hP
  apply transcendental_iff.mp hx P
  rw [aeval_def, RingHom.ext_int (algebraMap ℤ ℝ) (Int.castRingHom ℝ)]
  exact he

private theorem unbounded_approximations (bound : ℕ → ℝ) (hb : ∀ h, 0 < bound h) :
    ∃ x ∈ Ioo (1 : ℝ) 2, Transcendental ℤ x ∧
      ∀ H : ℕ, ∃ b c : ℤ, c ≠ 0 ∧ H < max b.natAbs c.natAbs ∧
        |(b : ℝ) + (c : ℝ) * x| < bound (max b.natAbs c.natAbs) := by
  let U (H : ℕ) : Set ℝ :=
    ⋃ p : {p : ℤ × ℤ // p.2 ≠ 0 ∧ H < max p.1.natAbs p.2.natAbs},
      {x | |(p.val.1 : ℝ) + (p.val.2 : ℝ) * x| < bound (max p.val.1.natAbs p.val.2.natAbs)}
  have hU_open (H : ℕ) : IsOpen (U H) := by
    refine isOpen_iUnion fun p => isOpen_lt ?_ continuous_const
    fun_prop
  have hU_dense (H : ℕ) : Dense (U H) := by
    refine Dense.mono ?_ Rat.denseRange_cast
    rintro _ ⟨q, rfl⟩
    let s : ℕ := H + 1
    let b : ℤ := -((s : ℤ) * q.num)
    let c : ℤ := ((s * q.den : ℕ) : ℤ)
    have hc : c ≠ 0 := by
      change ((s * q.den : ℕ) : ℤ) ≠ 0
      exact_mod_cast (Nat.mul_pos (Nat.succ_pos H) q.den_pos).ne'
    have hheight : H < max b.natAbs c.natAbs := by
      have hs : s ≤ s * q.den := Nat.le_mul_of_pos_right s q.den_pos
      exact (lt_of_lt_of_le (Nat.lt_succ_self H) (by change s ≤ (((s * q.den : ℕ) : ℤ)).natAbs; simpa only [Int.natAbs_natCast] using hs : s ≤ c.natAbs)).trans_le
        (le_max_right _ _)
    have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def, mul_div_cancel₀]
      exact (Nat.cast_pos.mpr q.den_pos).ne'
    have hzero : (b : ℝ) + (c : ℝ) * (q : ℝ) = 0 := by
      simp only [b, c, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [mul_assoc, hq, neg_add_cancel]
    refine mem_iUnion.mpr ⟨⟨(b, c), hc, hheight⟩, ?_⟩
    change |(b : ℝ) + (c : ℝ) * (q : ℝ)| < bound (max b.natAbs c.natAbs)
    simpa [hzero] using hb (max b.natAbs c.natAbs)
  let A : Set ℝ := {x | IsAlgebraic ℤ x}
  have hA : A.Countable := Algebraic.countable ℤ ℝ
  have hD : Dense (Aᶜ ∩ ⋂ H, U H) :=
    Dense.inter_of_Gδ hA.isGδ_compl (IsGδ.iInter_of_isOpen hU_open)
      (hA.dense_compl ℝ) (dense_iInter_of_isOpen_nat hU_open hU_dense)
  obtain ⟨x, hx, hxA, hxU⟩ :=
    hD.inter_open_nonempty (Ioo 1 2) isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))
  refine ⟨x, hx, hxA, fun H => ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp (mem_iInter.mp hxU H)
  exact ⟨p.val.1, p.val.2, p.property.1, p.property.2, hp⟩

private theorem exactDegree {x : ℝ} (hx₁ : 1 < x) (hx₂ : x < 2)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ∃ P : Polynomial ℤ, P.natDegree = k ∧ P ≠ 0 ∧
      |P.eval₂ (Int.castRingHom ℝ) x| ≤ (2 * x) ^ (n * k) / (n : ℝ) ^ (k * n) ∧
      ∀ l, (P.coeff l).natAbs ≤ 4 ^ (n * k) * n ^ n := by
  have hx₀ : 0 ≤ x := by linarith
  obtain ⟨P, hP, hdeg, hcoeff, hval⟩ :=
    closePolynomial hx₀ hx₂.le hk (pow_pos hn n)
  let d := k - P.natDegree
  have hpX : (X : Polynomial ℤ) ^ d ≠ 0 := pow_ne_zero _ X_ne_zero
  have hkn := Nat.le_mul_of_pos_left k hn
  refine ⟨P * X ^ d, ?_, mul_ne_zero hP hpX, ?_, fun l => ?_⟩
  · rw [natDegree_mul hP hpX, natDegree_X_pow, Nat.add_sub_of_le hdeg]
  · have hpow : x ^ d ≤ (2 * x) ^ (n * k) :=
      (pow_le_pow_left₀ hx₀ (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) ((Nat.sub_le _ _).trans hkn))
    rw [eval₂_mul, eval₂_pow, eval₂_X, abs_mul, abs_of_nonneg (pow_nonneg hx₀ _), mul_comm k n]
    rw [Nat.cast_pow, ← pow_mul] at hval
    rw [mul_comm]
    calc
      x ^ d * |P.eval₂ (Int.castRingHom ℝ) x| ≤
          x ^ d * (1 / (n : ℝ) ^ (n * k)) :=
        mul_le_mul_of_nonneg_left hval.le (pow_nonneg hx₀ _)
      _ = x ^ d / (n : ℝ) ^ (n * k) := by rw [← mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right hpow (by positivity)
  · rw [coeff_mul_X_pow']
    by_cases h : d ≤ l
    · simp only [if_pos h]
      exact (hcoeff (l - d)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hkn))
    · simp [h]

private theorem eval_norm_real (x : ℝ) (P : Polynomial ℤ) :
    ‖P.eval₂ (Int.castRingHom ℂ) (x : ℂ)‖ = |P.eval₂ (Int.castRingHom ℝ) x| := by
  have h := P.hom_eval₂ (Int.castRingHom ℝ) Complex.ofRealHom x
  rw [RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)] at h
  change ((P.eval₂ (Int.castRingHom ℝ) x : ℝ) : ℂ) = P.eval₂ (Int.castRingHom ℂ) (x : ℂ) at h
  rw [← h]
  exact Complex.norm_real _

end OMA.Aux_mo_436469

theorem OMA.solution : type_of% @OMA.S_mo_436469.main := by
  open Polynomial OMA.Aux_mo_436469 in
  intro bound hb
  obtain ⟨x, hx, htrans, hlin⟩ := unbounded_approximations bound hb
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  refine ⟨(x : ℂ), ?_, fun H => ?_⟩
  · intro k hk n hn
    obtain ⟨P, hdeg, hP, hval, hcoeff⟩ := exactDegree hx.1 hx.2 (k := k) (by omega) hn
    refine ⟨P, hdeg, ?_, ?_, fun l _ => hcoeff l⟩
    · rw [eval_norm_real]
      exact abs_pos.mpr (eval_ne_zero htrans hP)
    · rw [eval_norm_real, Complex.norm_of_nonneg hx₀]
      exact hval
  · obtain ⟨b, c, hc, hheight, hbc⟩ := hlin H
    let P : Polynomial ℤ := C b + monomial 1 c
    have hP : P ≠ 0 := by
      intro hz
      have hz' := congrArg (fun p : Polynomial ℤ => p.coeff 1) hz
      exact hc (by simpa only [P, coeff_add, coeff_C, if_neg (by decide : 1 ≠ 0), coeff_monomial, if_pos rfl, if_true, zero_add, coeff_zero] using hz')
    have hlin_eval : P.eval₂ (Int.castRingHom ℝ) x = (b : ℝ) + (c : ℝ) * x := by simp only [P, eval₂_add, eval₂_C, eval₂_monomial, Int.coe_castRingHom, pow_one]
    have hnorm : ‖(b : ℂ) + (c : ℂ) * (x : ℂ)‖ = |(b : ℝ) + (c : ℝ) * x| := by
      exact_mod_cast Complex.norm_real ((b : ℝ) + (c : ℝ) * x)
    refine ⟨b, c, hc, hheight, ?_, by rwa [hnorm]⟩
    rw [hnorm, ← hlin_eval]
    exact abs_pos.mpr (eval_ne_zero htrans hP)
