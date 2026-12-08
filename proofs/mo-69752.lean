import OMAStatements.S_mo_69752
import Mathlib

-- Problem: mo-69752
-- Upstream: https://mathoverflow.net/questions/69752
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux69752

lemma sin_antisym_sum (n : ℕ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, Real.sin (x j - x i) = 0 := by
  have h : ∑ i, ∑ j, Real.sin (x j - x i) = - ∑ i, ∑ j, Real.sin (x j - x i) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Real.sin_neg, neg_sub]
  linarith

end OMA.Aux69752

open OMA.Aux69752 in
theorem OMA.solution : type_of% @OMA.S_mo_69752.main := by
  refine ⟨fun n c ω₀ K₀ θ hc hθ => ?_, ?_⟩
  · have key : ∀ t, ∑ i, θ t i / c i = ∑ i, θ 0 i / c i + n * ω₀ * t := by
      let g : ℝ → ℝ := fun t => ∑ i, θ t i / c i - n * ω₀ * t
      have hg : ∀ t, HasDerivAt g 0 t := by
        intro t
        have h1 : HasDerivAt (fun s => ∑ i, θ s i / c i)
            (∑ i, c i * (ω₀ + K₀ * ∑ j, Real.sin (θ t j - θ t i)) / c i) t :=
          HasDerivAt.fun_sum (fun i _ => (hθ t i).div_const (c i))
        have h2 := (h1.sub ((hasDerivAt_id t).const_mul ((n : ℝ) * ω₀)))
        refine h2.congr_deriv ?_
        have e : ∀ i ∈ Finset.univ, c i * (ω₀ + K₀ * ∑ j, Real.sin (θ t j - θ t i)) / c i
            = ω₀ + K₀ * ∑ j, Real.sin (θ t j - θ t i) := fun i _ => by
          field_simp [hc i]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum,
          sin_antisym_sum n (θ t)]
        simp
      intro t
      have hc0 : g t = g 0 := is_const_of_deriv_eq_zero
        (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
      simp only [g] at hc0
      linarith
    refine ⟨key, fun Ω hΩ => ?_⟩
    have hL : Filter.Tendsto (fun t => (∑ i, θ t i / c i) / t) Filter.atTop
        (nhds (∑ i, Ω / c i)) := by
      have : Filter.Tendsto (fun t => ∑ i, (θ t i / t) / c i) Filter.atTop
          (nhds (∑ i, Ω / c i)) :=
        tendsto_finsetSum _ (fun i _ => (hΩ i).div_const (c i))
      refine this.congr' ?_
      filter_upwards with t
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    have hR : Filter.Tendsto (fun t => (∑ i, θ t i / c i) / t) Filter.atTop
        (nhds (n * ω₀)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => (∑ i, θ 0 i / c i) * t⁻¹ + n * ω₀)
          Filter.atTop (nhds ((∑ i, θ 0 i / c i) * 0 + n * ω₀)) :=
        (tendsto_inv_atTop_zero.const_mul _).add_const _
      rw [mul_zero, zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      rw [key t]
      field_simp
    have := tendsto_nhds_unique hL hR
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  · refine ⟨fun t => ![3 / 2 * t, 3 / 2 * t + Real.pi / 6], ?_, ?_⟩
    · intro t i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.sum_univ_two,
          Matrix.cons_val_one, sub_self, Real.sin_zero, zero_add,
          add_sub_cancel_left, Real.sin_pi_div_six, one_mul]
        exact ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).congr_deriv (by norm_num)
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Fin.sum_univ_two, Matrix.cons_val_zero, sub_self, Real.sin_zero, add_zero, one_mul]
        refine (((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).add_const (Real.pi / 6)).congr_deriv ?_
        have : 3 / 2 * t - (3 / 2 * t + Real.pi / 6) = -(Real.pi / 6) := by ring
        rw [this, Real.sin_neg, Real.sin_pi_div_six]
        norm_num
    · intro t i
      fin_cases i <;> simp
