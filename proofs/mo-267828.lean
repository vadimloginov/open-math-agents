import OMAStatements.S_mo_267828
import Mathlib

-- Problem: mo-267828
-- Upstream: https://mathoverflow.net/questions/267828
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_267828.main := by
  have general : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (Ω : Set E) (K : E → ℝ),
      Convex ℝ Ω →
      (∀ x ∈ Ω, 0 < K x) →
      ConcaveOn ℝ Ω (fun x => Real.log (K x)) →
      ∀ c : ℝ, Convex ℝ {x ∈ Ω | c ≤ K x} := by
    intro E _ _ Ω K hΩ hp hl c
    by_cases hc : 0 < c
    · convert hl.convex_ge (Real.log c) using 1
      ext x
      simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun hx => (Real.log_le_log_iff hc (hp x hx)).symm
    · have he : {x ∈ Ω | c ≤ K x} = Ω := by
        ext x
        exact ⟨fun h => h.1, fun hx => ⟨hx, (le_of_not_gt hc).trans (hp x hx).le⟩⟩
      rwa [he]
  refine ⟨general, ?_⟩
  intro E _ _ d t ht H
  let C := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
  have hC : 0 < C := by unfold C; positivity
  have hl : ConcaveOn ℝ Set.univ (fun p => Real.log (H p)) := by
    have hn : ConvexOn ℝ Set.univ (fun p : E × E => ‖p.1 - p.2‖) :=
      convexOn_univ_norm.comp_linearMap (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
    have hs := (hn.pow (fun _ _ => norm_nonneg _) 2).smul
      (show 0 ≤ (4 * t)⁻¹ by positivity)
    convert (concaveOn_const (Real.log C) convex_univ).sub hs using 1
    all_goals try rfl
    funext p
    change Real.log (C * Real.exp (-(‖p.1 - p.2‖ ^ 2) / (4 * t))) =
      Real.log C - (4 * t)⁻¹ * ‖p.1 - p.2‖ ^ 2
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hj (c : ℝ) : Convex ℝ {p : E × E | c ≤ H p} := by
    simpa using general (E × E) Set.univ H convex_univ
      (fun p _ => mul_pos hC (Real.exp_pos _)) hl c
  refine ⟨hl, hj, ?_⟩
  intro y c x hx z hz a b ha hb hab
  have h := hj c (x := (x, y)) hx (y := (z, y)) hz ha hb hab
  change c ≤ H (a • x + b • z, a • y + b • y) at h
  rwa [← add_smul, hab, one_smul] at h
