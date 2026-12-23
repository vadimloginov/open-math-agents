import OMAStatements.S_mo_132497
import Mathlib
-- ID: mo-132497
-- UTC: 2026-12-23T01:16:56Z
-- SHA: a9f08355a677d588b4f82b26ed2ab4a751080ac2
-- Model: GPT-6
-- Excludes finite simple pole expansions with the Hilbert multipliers
-- prescribed by the half-planes. General continuous profiles remain open.

open Complex Filter Topology Finset OMA.S_mo_132497

theorem OMA.partial_1 {n : ℕ} [NeZero n] (a r b : Fin n → ℂ)
    (ha : Function.Injective a) (hn : ∀ j, (a j).im ≠ 0)
    (hr : ∀ j, r j ≠ 0) (hb : ∀ j, b j = (if 0 < (a j).im then I else -I) * r j)
    (c : ℂ) : ¬ IsSimilaritySolution
      (fun x => ∑ j, r j / ((x : ℂ) - a j))
      (fun x => ∑ j, b j / ((x : ℂ) - a j)) c := by
  intro sol
  have nz (x : ℝ) (j) : (x : ℂ) - a j ≠ 0 := by
    intro e
    apply hn j
    rw [← sub_eq_zero.mp e, ofReal_im]
  have eqn (x : ℝ) :
      (x : ℂ) * (∑ j, r j / ((x : ℂ) - a j)) +
      I * (∑ j, r j / ((x : ℂ) - a j)) ^ 2 +
      2 * I * (∑ j, -b j / ((x : ℂ) - a j)^2) = c := by
    have d (j : Fin n) (_ : j ∈ univ) :
        HasDerivAt (fun y : ℝ => b j / ((y : ℂ) - a j)) (-b j / ((x : ℂ) - a j)^2) x := by
      simpa using ((hasDerivAt_const (x : ℂ) (b j)).div ((hasDerivAt_id' (x : ℂ)).sub_const (a j)) (nz x j)).comp_ofReal
    simpa only [(HasDerivAt.fun_sum d).deriv] using sol.2.2.2 x
  open Polynomial in
    have residues : ∀ j, r j ^ 2 = 2 * b j := by
      let D := ∏ j, (X - C (a j))
      let E := fun j : Fin n => ∏ k ∈ univ.erase j, (X - C (a k))
      let P := ∑ j, C (r j) * E j
      let Q := ∑ j, C (-b j) * E j ^ 2
      have de (z : ℂ) (j) : D.eval z = (z - a j) * (E j).eval z := by
        dsimp [D, E]
        rw [← mul_prod_erase _ _ (mem_univ j)]
        simp
      have pol : X * P * D + C I * P^2 + C (2*I) * Q = C c * D^2 := by
        apply Polynomial.eq_of_infinite_eval_eq
        apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
        rintro _ ⟨x, rfl⟩
        have pe : P.eval (x : ℂ) = (∑ j, r j / ((x : ℂ) - a j)) * D.eval (x : ℂ) := by
          unfold P
          rw [eval_finsetSum, Finset.sum_mul]
          apply sum_congr rfl
          intro j _
          rw [eval_mul, eval_C, de _ j]
          field_simp [nz x j]
        have qe : Q.eval (x : ℂ) = (∑ j, -b j / ((x : ℂ) - a j)^2) * D.eval (x : ℂ) ^ 2 := by
          unfold Q
          rw [eval_finsetSum, Finset.sum_mul]
          apply sum_congr rfl
          intro j _
          rw [eval_mul, eval_C, eval_pow, de _ j]
          field_simp [nz x j]
        simp only [Set.mem_ofPred_eq, eval_add, eval_mul, eval_pow, eval_C, eval_X, pe, qe]
        linear_combination (D.eval (x : ℂ))^2 * eqn x
      intro j
      have vanish (k) (hk : k ≠ j) : (E k).eval (a j) = 0 := by
        unfold E
        rw [eval_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hk, mem_univ j⟩) (by simp)
      have good : (E j).eval (a j) ≠ 0 := by
        unfold E
        rw [eval_prod]
        apply prod_ne_zero_iff.mpr
        intro k hk
        simpa using sub_ne_zero.mpr (ha.ne (Ne.symm (mem_erase.mp hk).1))
      have h := congrArg (Polynomial.eval (a j)) pol
      have dz : D.eval (a j) = 0 := by rw [de _ j]; simp
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, dz, P, Q, eval_finsetSum] at h
      rw [sum_eq_single j, sum_eq_single j] at h
      · apply mul_right_cancel₀ (show I * (E j).eval (a j)^2 ≠ 0 by exact mul_ne_zero I_ne_zero (pow_ne_zero _ good))
        linear_combination h

      · intro k _ hk; rw [vanish k hk]; ring
      · simp
      · intro k _ hk; rw [vanish k hk]; ring
      · simp
  have neg (j) (_ : j ∈ univ) : (r j * a j).re < 0 := by
    have e := residues j
    rw [hb, sq, ← mul_assoc] at e
    have ee := mul_right_cancel₀ (hr j) e
    rw [ee]
    split
    · simp; linarith
    · rename_i h; simp; linarith [lt_of_le_of_ne (le_of_not_gt h) (hn j)]
  let u (j : Fin n) (x : ℝ) := (x : ℂ) / (x - a j)
  have ul (j) : Tendsto (u j) atTop (𝓝 1) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul (a j))
    have v := (tendsto_const_nhds (x := (1 : ℂ))).sub h
    have w := v.inv₀ (by simp)
    simp only [ofReal_zero, mul_zero, sub_zero, inv_one] at w
    apply w.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [u]
    rw [ofReal_inv, show 1 - a j * (x : ℂ)⁻¹ = ((x : ℂ) - a j) / x by rw [sub_div, div_self (ofReal_ne_zero.mpr hx.ne'), div_eq_mul_inv]]
    simp
  let F (x : ℝ) := ∑ j, r j * u j x
  let G (x : ℝ) := ∑ j, -b j * (u j x)^2
  let M (x : ℝ) := ∑ j, (r j * a j) * u j x
  have fl : Tendsto F atTop (𝓝 (∑ j, r j)) := by
    simpa using tendsto_finsetSum univ (fun j _ => (ul j).const_mul (r j))
  have gl : Tendsto G atTop (𝓝 (∑ j, -b j)) := by
    simpa only [one_pow, mul_one] using tendsto_finsetSum univ (fun j _ => ((ul j).pow 2).const_mul (-b j))
  have ml : Tendsto M atTop (𝓝 (∑ j, r j * a j)) := by
    simpa using tendsto_finsetSum univ (fun j _ => (ul j).const_mul (r j * a j))
  let T (x : ℝ) := I * (F x)^2 + 2 * I * G x
  have tl := ((fl.pow 2).const_mul I).add (gl.const_mul (2 * I))
  have iden (x : ℝ) : (x : ℂ)^2 * (c - F x) = T x := by
    have ef : F x = (x : ℂ) * ∑ j, r j / ((x : ℂ) - a j) := by
      unfold F u
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    have eg : G x = (x : ℂ)^2 * ∑ j, -b j / ((x : ℂ) - a j)^2 := by
      unfold G u
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      field_simp [nz x j]
    unfold T
    rw [ef, eg, ← eqn x]
    ring
  have il : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have lim : Tendsto (fun x : ℝ => (x : ℂ) * (c - F x)) atTop (𝓝 0) := by
    have h := il.mul tl
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (x : ℂ)⁻¹ * T x = _
    rw [← iden]
    field_simp
  have he : c - ∑ j, r j = 0 := by
    apply tendsto_nhds_unique (fl.const_sub c)
    have h := il.mul lim
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_mul_cancel_left₀ (ofReal_ne_zero.mpr hx.ne') _
  have zero : ∑ j, r j * a j = 0 := by
    apply tendsto_nhds_unique ml
    have h := lim.neg
    rw [neg_zero] at h
    apply h.congr
    intro x
    dsimp [F, M, u]
    rw [sub_eq_zero.mp he, ← sum_sub_distrib, Finset.mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    field_simp [nz x j]
    ring
  have lt : (∑ j, r j * a j).re < 0 := by
    rw [Complex.re_sum]
    exact Finset.sum_neg neg univ_nonempty
  simp [zero] at lt
