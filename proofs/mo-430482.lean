import OMAStatements.S_mo_430482
import Mathlib

-- Problem: mo-430482
-- Upstream: https://mathoverflow.net/questions/430482
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430482.main) := by
  intro h
  obtain ⟨K, hK⟩ := h (fun _ => 0) contDiff_const
  let f : ℝ → ℝ := fun x => min |x| 1
  have hf : Continuous f := continuous_id.abs.min continuous_const
  have hb : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, fun x => ?_⟩
    unfold f
    rw [abs_of_nonneg (le_min (abs_nonneg x) zero_le_one)]
    exact min_le_right _ _
  obtain ⟨u, ⟨hi, hc, hd⟩, _⟩ := hK f hf hb
  have he : u (1/2) = f := by
    funext x
    have hu : ContinuousOn (fun s => u s x) (Set.Icc 0 (1/2 : ℝ)) := by
      exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨⟨hs.1, hs.2.trans (by norm_num)⟩, Set.mem_univ x⟩)
    obtain ⟨c, _, eq⟩ := exists_hasDerivAt_eq_slope (fun s => u s x)
      (fun _ => 0) (by norm_num : (0 : ℝ) < 1/2) hu (by
        intro t ht
        simpa using (hd t ⟨ht.1, ht.2.trans (by norm_num)⟩).2 x)
    rw [hi x] at eq
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (by norm_num))
  have hs := (hd (1/2) (by constructor <;> norm_num)).1
  rw [he] at hs
  apply not_differentiableAt_abs_zero
  apply (hs.differentiable (by norm_num) 0).congr_of_eventuallyEq
  filter_upwards [continuous_id.abs.continuousAt.eventually
    (gt_mem_nhds (by simp : |id (0 : ℝ)| < 1))] with x hx
  exact (min_eq_left (le_of_lt hx)).symm
