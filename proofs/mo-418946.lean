import OMAStatements.S_mo_418946
import Mathlib

-- Problem: mo-418946
-- Upstream: https://mathoverflow.net/questions/418946
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_418946

theorem OMA.solution : type_of% @OMA.S_mo_418946.main := by
  have maps : Set.MapsTo f (Set.Ico (0 : ℝ) 1) (Set.Ici 0) := by
    intro t ht
    exact div_nonneg ht.1 (sub_nonneg.mpr ht.2.le)
  have mono : StrictMonoOn f (Set.Ico (0 : ℝ) 1) := by
    intro x hx y hy h
    unfold f
    rw [div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
    linarith
  have right : ∀ s : ℝ, 0 ≤ s → f (g s) = s := by
    intro s hs
    have hp : 0 < 1 + s := by positivity
    have h : 1 - s / (1 + s) = 1 / (1 + s) := by field_simp; ring
    unfold f g
    rw [h]
    field_simp
  have dg : ∀ s : ℝ, 0 ≤ s → HasDerivAt g ((1 + s)⁻¹ ^ 2) s := by
    intro s hs
    have hp : 0 < 1 + s := by positivity
    unfold g
    convert (hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1) hp.ne' using 1
    all_goals first | rfl | (rw [inv_pow]; ring)
  refine ⟨⟨maps, mono.injOn, ?_⟩, ⟨?_, fun s hs => right s hs⟩, mono, ?_, dg, ?_⟩
  · intro s hs
    change 0 ≤ s at hs
    have hp : 0 < 1 + s := by positivity
    exact ⟨g s, ⟨div_nonneg hs hp.le, (div_lt_iff₀ hp).mpr (by linarith)⟩, right s hs⟩
  · intro t ht
    have hp := sub_pos.mpr ht.2
    have h : 1 + t / (1 - t) = 1 / (1 - t) := by field_simp; ring
    unfold g f
    rw [h]
    field_simp
  · intro t ht
    unfold f
    convert (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) (sub_pos.mpr ht).ne' using 1
    all_goals first | rfl | (rw [inv_pow]; ring)
  · intro t ht
    rw [(dg (f t) (maps ht)).deriv]
    have hp := sub_pos.mpr ht.2
    have h : 1 + f t = 1 / (1 - t) := by unfold f; field_simp; ring
    rw [h, one_div, inv_inv]
