import OMAStatements.S_mo_98911
-- ID: mo-98911
-- UTC: 2026-12-26T16:48:22Z
-- SHA: fc99de85dec6da9cbe553fffcf38b5d680d1a91c
-- Model: unknown
-- An index obstruction for partitions with equal expectation.
-- It does not construct an isomorphism for the remaining inclusions.
open OMA.S_mo_98911
open scoped InnerProductSpace

theorem OMA.partial_1 (N M : VonNeumannAlgebra H) (h : N ≤ M)
    (hi : HasFiniteIndex N M h) :
    ∃ (E : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra) (c : ℝ), 0 < c ∧
      (∀ a : N.toStarSubalgebra, E ⟨a.val, h a.property⟩ = a) ∧
      ∀ (n : ℕ) (p : Fin n → M.toStarSubalgebra) (j : Fin n),
        (∑ k, p k) = 1 → (∀ k, E (p k) = E (p j)) →
        star (p j) * p j = p j →
        ∀ v : H, v ≠ 0 → (p j).val v = v → (n : ℝ) * c ≤ 1 := by
  obtain ⟨E, c, hc, fixE, _, _, bound⟩ := hi
  refine ⟨E, c, hc, fixE, ?_⟩
  intro n p j hs he hp v hv hfix
  have h1 : E 1 = 1 := fixE 1
  have hs' : (n : ℂ) • E (p j) = 1 := by
    have hh := congrArg E hs
    rw [map_sum, h1] at hh
    rw [Nat.cast_smul_eq_nsmul]
    simpa only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hh
  have hv' : (n : ℂ) • (E (p j)).val v = v := by
    exact congrArg (fun T : N.toStarSubalgebra => T.val v) hs'
  have hb := bound (p j)
  rw [hp] at hb
  have hb' := hb.re_inner_nonneg_right v
  have hh := congrArg (fun w : H => (⟪v, w⟫_ℂ).re) hv'
  change 0 ≤ (⟪v, (E (p j)).val v - (c : ℂ) • (p j).val v⟫_ℂ).re at hb'
  rw [hfix, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    inner_self_eq_norm_sq_to_K] at hb'
  rw [inner_smul_right, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, inner_self_eq_norm_sq_to_K] at hh
  change 0 ≤ (⟪v, (E (p j)).val v⟫_ℂ).re - c * ((‖v‖ : ℂ)^2).re at hb'
  change (n : ℝ) * (⟪v, (E (p j)).val v⟫_ℂ).re = ((‖v‖ : ℂ)^2).re at hh
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hb' hh
  by_contra! hbad
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb'
  linarith only [hn, hh, mul_pos (sub_pos.mpr hbad) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))]

