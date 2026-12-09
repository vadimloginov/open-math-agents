import OMAStatements.S_mo_199185
import Mathlib

-- Problem: mo-199185
-- Upstream: https://mathoverflow.net/questions/199185
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux199185

open Polynomial IntermediateField

theorem f_form (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree = 3) :
    ∃ a b c : ℤ, f = X ^ 3 + C a * X ^ 2 + C b * X + C c := by
  refine ⟨f.coeff 2, f.coeff 1, f.coeff 0, ?_⟩
  have h3 : f.coeff 3 = 1 := by have := hm.coeff_natDegree; rwa [hd] at this
  conv_lhs => rw [f.as_sum_range' 4 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h3, ← C_mul_X_pow_eq_monomial]
  simp only [map_one, one_mul, pow_zero, mul_one, pow_one, zero_add]
  ring

/-- Step A+B: all roots of `g` have the same `N`-th power, a rational number. -/
theorem roots_pow (g : ℚ[X]) (hirr : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = 3)
    (α β : ℂ) (hne : α ≠ β) (hα : aeval α g = 0) (hβ : aeval β g = 0) (N : ℕ)
    (hpow : α ^ N = β ^ N) :
    ∃ r : ℚ, ∀ γ : ℂ, aeval γ g = 0 → γ ^ N = (r : ℂ) := by
  have hmin : g = minpoly ℚ β := minpoly.eq_of_irreducible_of_monic hirr hβ hmon
  have hdvd : ∀ h : ℚ[X], aeval β h = 0 → ∀ γ : ℂ, aeval γ g = 0 → aeval γ h = 0 := by
    intro h hh γ hγ
    have : g ∣ h := hmin ▸ minpoly.dvd ℚ β hh
    obtain ⟨q, rfl⟩ := this
    simp [hγ]
  have hint : IsIntegral ℚ β := ⟨g, hmon, hβ⟩
  have hfd : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional hint
  have hfr : Module.finrank ℚ ℚ⟮β⟯ = 3 := by rw [adjoin.finrank hint, ← hmin, hdeg]
  have hle : ℚ⟮β ^ N⟯ ≤ ℚ⟮β⟯ :=
    adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ β) N)
  have hdv : Module.finrank ℚ ℚ⟮β ^ N⟯ ∣ 3 := hfr ▸ finrank_dvd_of_le_right hle
  rcases (Nat.dvd_prime Nat.prime_three).mp hdv with h1 | h3
  · have hbot := finrank_adjoin_simple_eq_one_iff.mp h1
    obtain ⟨r, hr⟩ := mem_bot.mp hbot
    refine ⟨r, fun γ hγ => ?_⟩
    have := hdvd (X ^ N - C r) (by simp; rw [← hr]; simp) γ hγ
    simp at this
    linear_combination this
  · exfalso
    have heq : ℚ⟮β ^ N⟯ = ℚ⟮β⟯ := eq_of_le_of_finrank_eq hle (h3.trans hfr.symm)
    have hmem : β ∈ ℚ⟮β ^ N⟯ := heq ▸ mem_adjoin_simple_self ℚ β
    have hintN : IsIntegral ℚ (β ^ N) := hint.pow N
    have hmem2 : β ∈ (ℚ⟮β ^ N⟯).toSubalgebra := hmem
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hintN.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem2
    obtain ⟨q, hq⟩ := hmem2
    have hq' : aeval (β ^ N) q = β := hq
    have := hdvd (q.comp (X ^ N) - X) (by simp [aeval_comp, hq']) α hα
    simp only [map_sub, aeval_comp, aeval_X, map_pow] at this
    rw [hpow, hq'] at this
    exact hne (sub_eq_zero.mp this).symm

theorem real_part (a b c : ℤ) (ρ : ℝ) (hρ : 0 < ρ)
    (hnr : ∀ q : ℚ, q ^ 3 + a * q ^ 2 + b * q + c ≠ 0)
    (E1 : (b : ℝ) * ρ ^ 2 = c * a) (E3 : ρ ^ 6 = (c : ℝ) ^ 2) : a = 0 ∧ b = 0 := by
  have hc : (c : ℝ) ≠ 0 := by
    intro h
    rw [h] at E3
    have : 0 < ρ ^ 6 := by positivity
    linarith [this, E3]
  by_cases hb : b = 0
  · refine ⟨?_, hb⟩
    rw [hb] at E1
    have : (c : ℝ) * a = 0 := by rw [← E1]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · exact_mod_cast h
  · exfalso
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have haR : (a : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at E1
      rcases mul_eq_zero.mp E1 with h | h
      · exact hbR h
      · exact hρ.ne' (pow_eq_zero_iff (by norm_num) |>.mp h)
    have key : (c : ℝ) ^ 2 * ((c : ℝ) * a ^ 3 - b ^ 3) = 0 := by
      linear_combination (-(((b : ℝ) * ρ ^ 2) ^ 2 + (b : ℝ) * ρ ^ 2 * (c * a) + ((c : ℝ) * a) ^ 2)) * E1
        + (b : ℝ) ^ 3 * E3
    have key2 : (c : ℝ) * a ^ 3 - b ^ 3 = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hc
      · exact h
    have key3 : (c : ℚ) * a ^ 3 = b ^ 3 := by
      have : (c : ℝ) * a ^ 3 = b ^ 3 := by linear_combination key2
      exact_mod_cast this
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 from fun h => haR (by simp [h]))
    apply hnr (-(b : ℚ) / a)
    field_simp
    linear_combination key3

theorem fwd (g : ℚ[X]) (hirr : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = 3)
    (a b c : ℤ)
    (hev : ∀ z : ℂ, aeval z g = z ^ 3 + a * z ^ 2 + b * z + c)
    (hevQ : ∀ q : ℚ, g.eval q = q ^ 3 + a * q ^ 2 + b * q + c)
    (α β : ℂ) (hne : α ≠ β) (hα : aeval α g = 0) (hβ : aeval β g = 0) (N : ℕ) (hN : 0 < N)
    (hpow : α ^ N = β ^ N) (hβ0 : β ≠ 0) : a = 0 ∧ b = 0 := by
  obtain ⟨r, hr⟩ := roots_pow g hirr hmon hdeg α β hne hα hβ N hpow
  have hnr : ∀ q : ℚ, q ^ 3 + a * q ^ 2 + b * q + c ≠ 0 := by
    intro q hq
    have hroot : g.IsRoot q := by rw [IsRoot.def, hevQ, hq]
    have h1 := degree_eq_one_of_irreducible_of_root hirr hroot
    have h2 : g.natDegree = 1 := natDegree_eq_of_degree_eq_some h1
    omega
  have hρ : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
  have hnorm : ∀ γ : ℂ, aeval γ g = 0 → ‖γ‖ = ‖β‖ := by
    intro γ hγ
    have h1 : ‖γ‖ ^ N = ‖β‖ ^ N := by rw [← norm_pow, ← norm_pow, hr γ hγ, hr β hβ]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hN.ne').mp h1
  -- every root satisfies a quadratic relation
  have hquad : ∀ γ : ℂ, aeval γ g = 0 →
      ((b : ℂ) * (‖β‖ : ℂ) ^ 2 - c * a) * γ ^ 2 + ((a : ℂ) * (‖β‖ : ℂ) ^ 4 - c * b) * γ
        + ((‖β‖ : ℂ) ^ 6 - (c : ℂ) ^ 2) = 0 := by
    intro γ hγ
    have hγ' : γ ^ 3 + a * γ ^ 2 + b * γ + c = 0 := by rw [← hev]; exact hγ
    have hδ : (starRingEnd ℂ γ) ^ 3 + a * (starRingEnd ℂ γ) ^ 2 + b * (starRingEnd ℂ γ) + c = 0 := by
      have := congrArg (starRingEnd ℂ) hγ'
      simpa using this
    have hprod : γ * starRingEnd ℂ γ = (‖β‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm γ hγ]; push_cast; ring
    linear_combination γ ^ 3 * hδ - (c : ℂ) * hγ'
      - ((γ * starRingEnd ℂ γ) ^ 2 + (γ * starRingEnd ℂ γ) * (‖β‖ : ℂ) ^ 2 + ((‖β‖ : ℂ) ^ 2) ^ 2
        + a * γ * (γ * starRingEnd ℂ γ + (‖β‖ : ℂ) ^ 2) + b * γ ^ 2) * hprod
  -- three distinct roots
  have hsep : (g.map (algebraMap ℚ ℂ)).Separable := hirr.separable.map
  have hnd : (g.map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsep
  have hcard : (g.map (algebraMap ℚ ℂ)).roots.toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, hdeg]
  have hg0 : g.map (algebraMap ℚ ℂ) ≠ 0 := (hmon.map _).ne_zero
  have hzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (C ((b : ℂ) * (‖β‖ : ℂ) ^ 2 - c * a) * X ^ 2 + C ((a : ℂ) * (‖β‖ : ℂ) ^ 4 - c * b) * X
      + C ((‖β‖ : ℂ) ^ 6 - (c : ℂ) ^ 2)) (g.map (algebraMap ℚ ℂ)).roots.toFinset
    (by
      intro γ hγ
      rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def, eval_map_algebraMap] at hγ
      have := hquad γ hγ
      simpa using this)
    (by rw [hcard]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have e0 := congrArg (eval 0) hzero
  have e1 := congrArg (eval 1) hzero
  have e2 := congrArg (eval (-1)) hzero
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at e0 e1 e2
  have E1 : (b : ℝ) * ‖β‖ ^ 2 = c * a := by
    have : (b : ℂ) * (‖β‖ : ℂ) ^ 2 = c * a := by linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2 - e0
    exact_mod_cast this
  have E3 : ‖β‖ ^ 6 = (c : ℝ) ^ 2 := by
    have : (‖β‖ : ℂ) ^ 6 = (c : ℂ) ^ 2 := by linear_combination e0
    exact_mod_cast this
  exact real_part a b c ‖β‖ hρ hnr E1 E3

end OMA.Aux199185

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_199185.main := by
  intro f hm hd hirr
  obtain ⟨a, b, c, rfl⟩ := OMA.Aux199185.f_form f hm hd
  have hev : ∀ z : ℂ, aeval z ((X ^ 3 + C a * X ^ 2 + C b * X + C c : ℤ[X]).map
      (Int.castRingHom ℚ)) = z ^ 3 + a * z ^ 2 + b * z + c := by
    intro z; simp
  have hevQ : ∀ q : ℚ, ((X ^ 3 + C a * X ^ 2 + C b * X + C c : ℤ[X]).map
      (Int.castRingHom ℚ)).eval q = q ^ 3 + a * q ^ 2 + b * q + c := by
    intro q; simp
  have hevZ : ∀ z : ℂ, aeval z (X ^ 3 + C a * X ^ 2 + C b * X + C c : ℤ[X])
      = z ^ 3 + a * z ^ 2 + b * z + c := by
    intro z; simp
  have hdeg : ((X ^ 3 + C a * X ^ 2 + C b * X + C c : ℤ[X]).map
      (Int.castRingHom ℚ)).natDegree = 3 := by
    rw [hm.natDegree_map, hd]
  constructor
  · rintro ⟨α, β, hne, hα, hβ, hfin⟩
    obtain ⟨N, hN, hpowN⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hβ0 : β ≠ 0 := by
      rintro rfl
      simp [hN.ne'] at hpowN
    have hpow : α ^ N = β ^ N := by
      rw [div_pow] at hpowN
      exact (div_eq_one_iff_eq (pow_ne_zero N hβ0)).mp hpowN
    rw [hevZ] at hα hβ
    obtain ⟨ha, hb⟩ := OMA.Aux199185.fwd _ hirr (hm.map _) hdeg a b c hev hevQ α β hne
      (by rw [hev]; exact hα) (by rw [hev]; exact hβ) N hN hpow hβ0
    refine ⟨c, ?_⟩
    rw [ha, hb]; simp
  · rintro ⟨c', hc'⟩
    have e0 := congrArg (eval 0) hc'
    have e1 := congrArg (eval 1) hc'
    have e2 := congrArg (eval (-1)) hc'
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at e0 e1 e2
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc0 : c ≠ 0 := by
      intro h0
      have hroot : ((X ^ 3 + C a * X ^ 2 + C b * X + C c : ℤ[X]).map
          (Int.castRingHom ℚ)).IsRoot 0 := by rw [IsRoot.def, hevQ]; simp [h0]
      have h1 := degree_eq_one_of_irreducible_of_root hirr hroot
      have h2 : ((X ^ 3 + C a * X ^ 2 + C b * X + C c : ℤ[X]).map
          (Int.castRingHom ℚ)).natDegree = 1 := natDegree_eq_of_degree_eq_some h1
      omega
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-(c : ℂ)) (n := 3) (by norm_num)
    have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hβ0 : β ≠ 0 := by
      rintro rfl
      have : (c : ℂ) = 0 := by linear_combination hβ
      exact hc0 (by exact_mod_cast this)
    refine ⟨β * Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)), β, ?_, ?_, ?_, ?_⟩
    · intro h
      have : Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) = 1 :=
        mul_left_cancel₀ hβ0 (by rw [h, mul_one])
      exact hω.ne_one (by norm_num) this
    · rw [hevZ, ha, hb, mul_pow, hω.pow_eq_one, hβ]; simp
    · rw [hevZ, ha, hb, hβ]; simp
    · rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hβ0]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hω.pow_eq_one⟩
