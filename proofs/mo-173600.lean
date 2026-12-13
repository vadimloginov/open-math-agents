import OMAStatements.S_mo_173600
import Mathlib

-- Problem: mo-173600
-- Upstream: https://mathoverflow.net/questions/173600
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial Finset OMA.S_mo_173600 Filter

theorem OMA.solution : type_of% @OMA.S_mo_173600.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ a b
    simp only [qf1Diff, qf1Mul, Prod.mk.injEq, and_true]
    ring
  · intro k _ q h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero)
  · intro k _ p
    change (∃ q, X ^ 2 * q = p) ↔ _
    simp only [eq_comm (a := _ * _) (b := p), ← dvd_def, X_pow_dvd_iff]
    constructor
    · intro h
      exact ⟨by rw [← coeff_zero_eq_eval_zero]; exact h 0 (by decide), h 1 (by decide)⟩
    · rintro ⟨h, h'⟩ i hi
      interval_cases i
      · exact (coeff_zero_eq_eval_zero p).trans h
      · exact h'
  · intro k _ s hs a b c
    let L : (Fin s → k) →ₗ[k] k × k × k :=
      { toFun := fun x => (∑ i, x i * a i, ∑ i, x i * b i, ∑ i, x i * c i)
        map_add' := by intros; simp [add_mul, sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, mul_sum] }
    by_contra! h
    have sur : Function.Surjective L := by
      rintro ⟨u,v,w⟩
      obtain ⟨x,hx,hy,hz⟩ := h u v w
      exact ⟨x, Prod.ext hx (Prod.ext hy hz)⟩
    have dim := LinearMap.finrank_le_finrank_of_surjective sur
    simp [Module.finrank_prod] at dim
    omega
  · intro k _ s hs a b c
    let L : (Fin s → k × k) →ₗ[k] (Fin 4 → k) :=
      { toFun := syzygyMap a b c
        map_add' := by
          intro x y
          funext i
          fin_cases i <;> simp [syzygyMap, add_mul, sum_add_distrib] <;> ring
        map_smul' := by
          intro r x
          funext i
          fin_cases i <;> simp [syzygyMap, mul_assoc, mul_sum, mul_add] }
    by_contra! h
    have inj : Function.Injective L := by
      intro x y he
      by_contra hne
      exact h (x - y) (sub_ne_zero.mpr hne) (show L (x - y) = 0 by rw [map_sub, he, sub_self])
    have dim := LinearMap.finrank_le_finrank_of_injective inj
    simp [Module.finrank_pi_fintype, Module.finrank_prod] at dim
    omega
  · intro C d
    have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
      (show (1 : ℝ) < 2 by norm_num)).const_mul_left (2 * (C : ℝ))
    have ev := h.eventuallyLT_norm_of_eventually_pos (Eventually.of_forall fun n => by
      simp only [Real.norm_eq_abs]
      positivity)
    obtain ⟨m, hm, hp⟩ := (ev.and (eventually_ge_atTop 1)).exists
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * (C : ℝ) * (↑(n+1 : ℕ) : ℝ)^d),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^(n+1))] at hm
    rw [pow_succ] at hm
    refine ⟨n, ?_⟩
    have hn : (C : ℝ) * (↑(n+1 : ℕ) : ℝ)^d < 2^n := by linarith
    exact_mod_cast hn
  · intro R _ f g h
    constructor
    · intro z hz
      exact h.1 z (congrArg Prod.snd hz)
    · rintro ⟨x,y⟩
      constructor
      · intro he
        change f * x + g * y = 0 at he
        obtain ⟨z,hx,hy⟩ := h.2 (-x) y (by rw [mul_neg]; linear_combination -he)
        exact ⟨z, Prod.ext (by change -g * z = x; rw [neg_mul, ← hx, neg_neg]) hy.symm⟩
      · rintro ⟨z,hz⟩
        rw [← hz]
        simp only [koszulD1, koszulD2]
        ring
