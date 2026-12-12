import OMAStatements.S_mo_296238
import Mathlib

-- Problem: mo-296238
-- Upstream: https://mathoverflow.net/questions/296238
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_296238.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    dsimp
    have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have hi : (n : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hn'
    have hp : 0 < (n : ℚ)⁻¹ := by positivity
    refine ⟨by linarith, ?_⟩
    rintro ⟨N, hN, e⟩
    by_cases h : N = 1
    · subst N
      norm_num at e
      linarith
    have hN' : (2 : ℚ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    linarith [(div_le_iff₀ (show (0 : ℚ) < N by linarith)).2 (show (2 : ℚ) ≤ 1 * N by linarith)]
  · intro p q hp hq
    dsimp
    have a : (0 : ℚ) < p := by positivity
    have b : (0 : ℚ) < q := by positivity
    refine ⟨by linarith [inv_pos.mpr a, inv_pos.mpr b], ?_, ?_⟩
    · rintro ⟨N, hN, u, v, e⟩
      have i : (p : ℚ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN u
      have j : (q : ℚ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN v
      rw [div_eq_mul_inv] at e
      have eq : (p : ℚ)⁻¹ = (q : ℚ)⁻¹ := by
        linarith [inv_anti₀ a i, inv_anti₀ b j]
      exact_mod_cast inv_injective eq
    · rintro rfl
      refine ⟨p, by omega, dvd_refl _, dvd_refl _, ?_⟩
      rw [div_eq_mul_inv]
      ring
  · intro g L h e
    have bound : (L.length : ℚ) / 2 ≤ (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum := by
      clear e
      induction L with
      | nil => simp
      | cons n l ih =>
        have hn : (2 : ℚ) ≤ n := by exact_mod_cast h n (by simp)
        specialize ih (fun m hm => h m (by simp [hm]))
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 2) hn]
    have hg : (g : ℚ) < 1 := by linarith [Nat.cast_nonneg (α := ℚ) L.length]
    have hl : (L.length : ℚ) < 4 := by linarith [Nat.cast_nonneg (α := ℚ) g]
    norm_cast at hg hl
    omega
  · intro L K p q f u v hL hp hq h f0 fL pos u0 uL
    have a : 0 < (p : ℝ)⁻¹ := by positivity
    have b : 0 < (q : ℝ)⁻¹ := by positivity
    constructor
    · obtain ⟨x, hx, ex⟩ := exists_hasDerivAt_eq_slope u v hL
        (fun r hr => (h r hr).2.1.continuousAt.continuousWithinAt)
        (fun r hr => (h r (Set.Ioo_subset_Icc_self hr)).2.1)
      rw [uL, u0, sub_zero] at ex
      have neg : v x < 0 := ex.trans_lt (div_neg_of_neg_of_pos (by linarith) hL)
      by_contra! hk
      linarith [(h x (Set.Ioo_subset_Icc_self hx)).2.2, mul_nonpos_of_nonpos_of_nonneg hk (pos x hx).le]
    · let E := fun r => u r ^ 2 + K * f r ^ 2
      have hd : ∀ r ∈ Set.Icc 0 L, HasDerivAt E 0 r := by
        intro r hr
        obtain ⟨d, d', eq⟩ := h r hr
        convert! (d'.pow 2).add ((d.pow 2).const_mul K) using 1
        linear_combination -2 * u r * eq
      obtain ⟨x, _, ex⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hL
        (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
        (fun r hr => hd r (Set.Ioo_subset_Icc_self hr))
      have ee := (div_eq_zero_iff.mp ex.symm).resolve_right (sub_ne_zero.mpr hL.ne')
      simp [E, f0, fL, u0, uL, sub_eq_zero] at ee
      exact ee.symm
  · intro K p hk hp
    let s := Real.sqrt K
    have hs : 0 < s := Real.sqrt_pos.mpr hk
    have sq : s ^ 2 = K := Real.sq_sqrt hk.le
    let a := (p : ℝ)⁻¹
    have ha : 0 < a := by unfold a; positivity
    refine ⟨Real.pi / s, fun r => Real.sin (r * s) * (a / s),
      fun r => Real.cos (r * s) * a, fun r => -Real.sin (r * s) * s * a,
      div_pos Real.pi_pos hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r _
      have d := (hasDerivAt_id' r).mul_const s
      refine ⟨?_, ?_, ?_⟩
      · convert! d.sin.mul_const (a / s) using 1
        field_simp
      · convert! d.cos.mul_const a using 1
        ring
      · rw [← sq]
        field_simp
        ring
    · simp
    · simp [div_mul_cancel₀ _ hs.ne']
    · intro r hr
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr.1 hs)
        ((lt_div_iff₀ hs).mp hr.2)) (div_pos ha hs)
    · simp [a]
    · simp [div_mul_cancel₀ _ hs.ne', a]
