import OMAStatements.S_mo_177134
import Mathlib

-- Problem: mo-177134
-- Upstream: https://mathoverflow.net/questions/177134
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter Topology OMA.S_mo_177134

namespace OMA.Aux_mo_177134

lemma bounds (t : ℝ) : 0 < p t ∧ p t < 1 := by
  unfold p
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by simp [Real.exp_pos])⟩

lemma dp (t : ℝ) : HasDerivAt p (p t * (1 - p t)) t := by
  unfold p
  have h := ((((hasDerivAt_id' t).neg.exp).const_add 1).inv (by positivity))
  convert h using 1 <;> try rfl
  simp only [Pi.neg_apply]
  field_simp
  ring

noncomputable def g (s x : ℝ) := x^2 / (|x| + |1-x| * Real.exp s)

lemma gc : Continuous (Function.uncurry g) := by
  unfold Function.uncurry g
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  by_cases h : x.2 = 0
  · simp [h]
  · positivity

lemma gs (s : ℝ) : Continuous (g s) :=
  gc.comp (continuous_const.prodMk continuous_id)

lemma transform (s t : ℝ) :
    shifted s t = (Real.exp s - 1) * g s (p (t+s)) * (p (t+s) * (1-p (t+s))) := by
  have b := bounds (t+s)
  unfold shifted bracket g
  rw [abs_of_pos b.1, abs_of_pos (sub_pos.mpr b.2)]
  have he : Real.exp (-t) = Real.exp (-(t+s)) * Real.exp s := by
    rw [← Real.exp_add, show -(t+s)+s = -t by ring]
  have hd : 0 < p (t+s) + (1-p (t+s))*Real.exp s :=
    add_pos b.1 (mul_pos (sub_pos.mpr b.2) (Real.exp_pos _))
  field_simp
  unfold p
  rw [he]
  field_simp
  ring

lemma changeVar (s R : ℝ) :
    (∫ t in (-R-s)..(R-s), shifted s t) =
    (Real.exp s - 1) * ∫ x in p (-R)..p R, g s x := by
  have pc : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := -R-s) (b := R-s) (f := fun t => p (t+s))
    (f' := fun t => p (t+s)*(1-p (t+s)))
    (fun t _ => by simpa [Function.comp_def] using (dp (t+s)).comp t ((hasDerivAt_id' t).add_const s))
    (by fun_prop) (gs s)
  simp only [sub_add_cancel] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  simp only [Function.comp_apply, ← mul_assoc, transform]

noncomputable def J (s : ℝ) := ∫ x in (0:ℝ)..1, g s x

lemma dM : HasDerivAt (fun s => (Real.exp s - 1) * J s) (1/3) 0 := by
  have jc : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' gc 0 1
  have j0 : J 0 = 1/3 := by
    unfold J
    trans ∫ x in (0:ℝ)..1, x^2
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp [g, abs_of_nonneg hx.1, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    · rw [integral_pow]
      norm_num
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)).mul
    ((jc.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa [j0, mul_assoc] using h

lemma limitM (s : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (-R-s)..(R-s), shifted s t) atTop
      (𝓝 ((Real.exp s - 1) * J s)) := by
  have hp : Tendsto p atTop (𝓝 1) := by
    unfold p
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa [p, Function.comp_def] using h.inv₀ (by norm_num)
  have hn : Tendsto (fun R => p (-R)) atTop (𝓝 0) := by
    simpa [p, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1:ℝ) Real.tendsto_exp_atTop))
  have hi := fun a b => (gs s).intervalIntegrable a b (μ := MeasureTheory.volume)
  have hc := intervalIntegral.continuous_primitive hi 0
  have h := ((hc.tendsto 1).comp hp).sub ((hc.tendsto 0).comp hn)
  simp only [Function.comp_def, intervalIntegral.integral_same, sub_zero] at h
  simp only [changeVar]
  apply tendsto_const_nhds.mul
  refine h.congr fun R => ?_
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (p (-R))) (hi (p (-R)) (p R))).symm

end OMA.Aux_mo_177134

open OMA.Aux_mo_177134

theorem OMA.solution : type_of% @OMA.S_mo_177134.main := by
  refine ⟨?_, dp, ?_, ?_, ?_, ?_, fun s => (Real.exp s - 1) * J s, by simp, dM, limitM⟩
  · apply strictMono_of_deriv_pos
    intro t
    rw [(dp t).deriv]
    exact mul_pos (bounds t).1 (sub_pos.mpr (bounds t).2)
  · intro e q z
    simp only [ham, mul_eq_zero, sub_eq_zero, or_assoc, eq_comm (a := 1+e)]
  · intro e z hz
    apply strictMono_of_deriv_pos
    intro t
    obtain ⟨a,b,c⟩ := hz t
    rw [c.deriv]
    exact mul_pos a (sub_pos.mpr b)
  · intro e q z
    unfold ham
    constructor
    · convert ((((hasDerivAt_id' q).const_sub z).mul_const z).mul_const (1+e-z)) using 1 <;> try rfl
      ring
    · have h := hasDerivAt_id' z
      convert (((h.sub_const q).mul h).mul (h.const_sub (1+e))) using 1 <;> try rfl
      simp only [Pi.mul_apply]
      ring
  · intro t
    simp [shifted, bracket]
    ring
