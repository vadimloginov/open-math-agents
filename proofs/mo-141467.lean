import OMAStatements.S_mo_141467
import Mathlib

-- Problem: mo-141467
-- Upstream: https://mathoverflow.net/questions/141467
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_141467

lemma scale (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x t : ℝ) :
    HasDerivAt (fun s : ℝ => s * g (s ^ 2 * x))
      (2 * (t ^ 2 * x * deriv g (t ^ 2 * x) + 1 / 2 * g (t ^ 2 * x))) t := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have ht := hasDerivAt_id' t
  convert ht.mul ((hd (t ^ 2 * x)).hasDerivAt.comp t ((ht.pow 2).mul_const x)) using 1
  all_goals first | rfl | (simp only [Function.comp_apply, Pi.pow_apply]; ring)

end OMA.Aux_mo_141467

open OMA.Aux_mo_141467

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141467.main) := by
  intro H
  have hk : ∀ y : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) y →
      (∀ x : ℝ, x * deriv y x + (1 / 2 : ℝ) * y x = 0) →
      ∀ x : ℝ, y x = 0 := by
    intro y hy he x
    let u := fun t : ℝ => t * y (t ^ 2 * x)
    have hd : ∀ t, HasDerivAt u 0 t := by
      intro t
      simpa only [he, mul_zero] using scale y hy x t
    have hu : Differentiable ℝ u := fun t => (hd t).differentiableAt
    simpa [u] using is_const_of_deriv_eq_zero hu (fun t => (hd t).deriv) 1 0
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨g, hg, hc, he⟩ := H hk f f.contDiff f.hasCompactSupport
  let u := fun t : ℝ => t * g (t ^ 2 * 1)
  have hd : ∀ t, HasDerivAt u (-2 * f (t ^ 2 * 1)) t := by
    intro t
    rw [← he]
    convert scale g hg 1 t using 1
    ring
  have hu : Differentiable ℝ u := fun t => (hd t).differentiableAt
  have ha : Antitone u := antitone_of_deriv_nonpos hu fun t => by
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) f.nonneg
  obtain ⟨b, hb⟩ := hc.isCompact.bddAbove
  have hz : u = fun _ => 0 := by
    funext t
    let r := |t| + |b| + 1
    have hr : b < r ^ 2 := by
      nlinarith [sq_nonneg (r - 1), le_abs_self b, abs_nonneg t, abs_nonneg b,
        show r = |t| + |b| + 1 from rfl]
    have hzero : g (r ^ 2) = 0 := by
      by_contra hn
      exact hr.not_ge (hb (subset_closure (show r ^ 2 ∈ Function.support g from hn)))
    have h1 : t ≤ r := by unfold r; linarith [le_abs_self t, abs_nonneg b]
    have h2 : -r ≤ t := by unfold r; linarith [neg_le_abs t, abs_nonneg b]
    exact le_antisymm (by simpa [u, hzero] using ha h2)
      (by simpa [u, hzero] using ha h1)
  have hh := (hd 0).deriv
  rw [hz] at hh
  norm_num at hh
  exact one_ne_zero (f.eventuallyEq_one.eq_of_nhds.symm.trans hh)
