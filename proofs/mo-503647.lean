import OMAStatements.S_mo_503647
import Mathlib

-- Problem: mo-503647
-- Upstream: https://mathoverflow.net/questions/503647
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_503647

theorem OMA.solution : type_of% @OMA.S_mo_503647.main := by
  have localOrder (s : DiscSection) (b : BoundaryLog)
      (h : ∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) :
      meromorphicOrderAt s.value 0 = (winding b : WithTop ℤ) := by
    let L : ℝ → ℂ := fun t => s.exponent * ((t : ℂ) * periodC) + s.logUnit (circleParam t)
    have hc : Continuous circleParam := by unfold circleParam; fun_prop
    have hl : Continuous L := by
      exact Continuous.add (by fun_prop) (s.cont.comp hc)
    have he (t : ℝ) : Complex.exp (L t) = Complex.exp (b.path t) := by
      simp only [L, Complex.exp_add, Complex.exp_int_mul, h, DiscSection.value, circleParam]
    have hd : (fun t => b.path t - L t) = fun _ : ℝ => b.path 0 - L 0 := by
      apply Complex.isCoveringMap_exp.eq_of_comp_eq (b.cont.sub hl) continuous_const _ 0 rfl
      funext t
      apply Subtype.ext
      change Complex.exp (b.path t - L t) = Complex.exp (b.path 0 - L 0)
      simp [Complex.exp_sub, he, Complex.exp_ne_zero]
    have h1 := congrFun hd 1
    have hp : circleParam 1 = circleParam 0 := by
      simp [circleParam, periodC, Complex.exp_two_pi_mul_I]
    change b.path 1 - L 1 = b.path 0 - L 0 at h1
    simp only [L, hp, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, mul_zero,
      zero_add] at h1
    have hw : b.path 1 = b.path 0 + winding b * periodC :=
      Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp b.closedExp)
    have hn : winding b = s.exponent := by
      have hn' : (winding b : ℂ) * periodC = s.exponent * periodC := by
        linear_combination h1 - hw
      exact_mod_cast mul_right_cancel₀ (show periodC ≠ 0 by unfold periodC; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) hn'
    rw [hn]
    have hm : MeromorphicAt s.value 0 :=
      ((analyticAt_id.meromorphicAt).zpow s.exponent).mul s.analytic.cexp'.meromorphicAt
    refine (meromorphicOrderAt_eq_int_iff hm).2 ⟨_, s.analytic.cexp', Complex.exp_ne_zero _, ?_⟩
    exact Filter.Eventually.of_forall fun z => by simp [DiscSection.value]
  refine ⟨localOrder, ?_⟩
  intro I F _ ν s b h
  have hd : degree s = obstruction b (curveChain ν) := by
    unfold degree curveChain
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [localOrder (s i) (b (ν i)) (h i), obstruction]
  refine ⟨hd, ?_⟩
  intro B hB hn k hk hm
  have hz := hB _ hm
  rw [map_zsmul, ← hd, zsmul_eq_mul] at hz
  exact mul_ne_zero hk hn hz
