import OMAStatements.S_mo_359235
import Mathlib

-- Problem: mo-359235
-- Upstream: https://mathoverflow.net/questions/359235
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_359235 in
theorem OMA.solution : type_of% @OMA.S_mo_359235.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, h⟩
    by_contra hc
    simp only [not_or, not_not, Prod.swap] at hc
    exact h (by simp_all [Prod.ext_iff])
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold chartX
      fun_prop (disch := exact hp)
    · simp [chartX, undoX, hp, mul_div_cancel₀]
    · intro a ha
      simp only [chartX, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
      ext <;> simp <;> exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha)
    · intro h2
      refine ⟨?_, ?_⟩
      · simp [chartX, switchChart, Prod.swap, hp, h2, mul_div_cancel₀]
      · unfold switchChart
        have : (chartX p).1 ≠ 0 := by simp [chartX, hp, h2]
        exact (differentiableAt_fst.inv this).prodMk (differentiableAt_fst.mul differentiableAt_snd)
  · intro p hp
    refine ⟨?_, ?_⟩
    · unfold undoX
      exact differentiableAt_snd.prodMk (differentiableAt_fst.mul differentiableAt_snd)
    · simp [chartX, undoX, hp]
  · have hn : ∀ p : Punctured, ‖p.1‖ ≠ 0 := fun p => norm_ne_zero_iff.mpr p.2
    let e : Punctured ≃ₜ Sphere3 × ℝ :=
      { toFun := fun p => (⟨‖p.1‖⁻¹ • p.1, by
            simp [norm_smul, inv_mul_cancel₀ (hn p)]⟩, Real.log ‖p.1‖)
        invFun := fun x => ⟨Real.exp x.2 • x.1.1, by
            have h1 : x.1.1 ≠ 0 := by
              intro h; have := x.1.2; simp [h] at this
            simp [smul_eq_zero, Real.exp_ne_zero, h1]⟩
        left_inv := by
          intro p
          ext1
          simp only
          rw [Real.exp_log (norm_pos_iff.mpr p.2), smul_smul, mul_inv_cancel₀ (hn p), one_smul]
        right_inv := by
          rintro ⟨s, r⟩
          have hs : ‖s.1‖ = 1 := by simpa using s.2
          have hnorm : ‖Real.exp r • s.1‖ = Real.exp r := by
            rw [norm_smul, hs]; simp [abs_of_pos (Real.exp_pos r)]
          ext1
          · ext1; simp only; rw [hnorm, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero r), one_smul]
          · simp only; rw [hnorm, Real.log_exp]
        continuous_toFun := by
          apply Continuous.prodMk
          · apply Continuous.subtype_mk
            exact (continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val
          · exact continuous_subtype_val.norm.log hn
        continuous_invFun := by
          apply Continuous.subtype_mk
          exact (Real.continuous_exp.comp continuous_snd).smul
            (continuous_subtype_val.comp continuous_fst) }
    refine ⟨Prod.map id (fun r : ℝ => (r : AddCircle (1:ℝ))) ∘ e, ?_, ?_⟩
    · exact (IsOpenQuotientMap.id.prodMap (QuotientAddGroup.isOpenQuotientMap_mk)).comp
        e.isOpenQuotientMap
    · intro p q
      have hp := norm_pos_iff.mpr p.2
      have hq := norm_pos_iff.mpr q.2
      simp only [Function.comp_apply, Prod.map_apply, id, e, Homeomorph.homeomorph_mk_coe,
        Equiv.coe_fn_mk, Prod.mk.injEq, Subtype.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := (QuotientAddGroup.eq).1 h2
        simp only [zsmul_eq_mul, mul_one] at hk
        refine ⟨-k, ?_⟩
        have hpq : p.1 = (‖p.1‖ * ‖q.1‖⁻¹) • q.1 := by
          rw [mul_smul, ← h1, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
        have hk' : ((-k : ℤ) : ℝ) = Real.log ‖p.1‖ - Real.log ‖q.1‖ := by
          push_cast; linarith
        rw [hpq, hk', Real.exp_sub, Real.exp_log hp, Real.exp_log hq, div_eq_mul_inv]
      · rintro ⟨n, hn⟩
        have hnorm : ‖p.1‖ = Real.exp n * ‖q.1‖ := by
          rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        constructor
        · rw [hnorm, hn, smul_smul]
          congr 1
          field_simp
        · rw [hnorm, Real.log_mul (Real.exp_ne_zero _) hq.ne', Real.log_exp]
          exact (QuotientAddGroup.eq).2 ⟨-n, by simp⟩
  · rintro ⟨k, hk⟩
    let L : ℚ ≃ₗ[ℚ] (ℤ →+ ℚ) :=
      { toFun := fun q => zmultiplesHom ℚ q
        invFun := fun f => f 1
        map_add' := by intro a b; ext; simp
        map_smul' := by intro a b; ext; simp
        left_inv := by intro q; simp
        right_inv := by intro f; ext; simp }
    rw [← L.finrank_eq, Module.finrank_self] at hk
    omega
