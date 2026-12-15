import OMAStatements.S_mo_479909
import Mathlib

-- Problem: mo-479909
-- Upstream: https://mathoverflow.net/questions/479909
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_479909
open scoped ContDiff Matrix

theorem OMA.solution : type_of% @OMA.S_mo_479909.main := by
  intro γ hγ hper hreg
  let G : ℝ × ℝ → Space := fun p => p.2 • deriv γ p.1
  have hd : ContDiff ℝ 1 (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2.of_le (by simp)
  have hg : ContDiff ℝ 1 G := contDiff_snd.smul (hd.comp contDiff_fst)
  obtain ⟨v, hv⟩ := (hg.dense_compl_range_of_finrank_lt_finrank (by
    simp [Space, Module.finrank_prod])).nonempty
  let F : ℝ × ℝ → Space := fun p => γ p.1 + p.2 • v
  refine ⟨F, (hγ.comp contDiff_fst).add (contDiff_snd.smul contDiff_const),
    fun t s => ?_, fun s => ?_, ?_⟩
  · simp only [F, hper s]
  · simp [F]
  have ht : dt F = fun _ => v := by
    funext p
    change deriv (fun t => γ p.1 + t • v) p.2 = v
    rw [deriv_const_add, deriv_smul_const (c := fun t : ℝ => t) differentiableAt_id]
    simp
  intro p _
  constructor
  · unfold normal ds
    rw [ht]
    change deriv (fun s => γ s + p.2 • v) p.1 ⨯₃ v ≠ 0
    rw [deriv_add_const, ← cross_anticomm, neg_ne_zero,
      crossProduct_ne_zero_iff_linearIndependent, linearIndependent_fin2]
    exact ⟨hreg p.1, fun a ha => hv ⟨(p.1, a), ha⟩⟩
  · rw [curvatureNumerator, ht]
    simp [ds, dt]
