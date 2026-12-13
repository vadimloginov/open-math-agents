import OMAStatements.S_mo_165197
import Mathlib

-- Problem: mo-165197
-- Upstream: https://mathoverflow.net/questions/165197
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_165197.main := by
  intro G _ V _ _ ρ
  have restrictAction (s : Set V) (hs : ∀ g v, v ∈ s ↔ ρ g v ∈ s) :
      ∃ a : G → s ≃ₜ s,
        (∀ g (x : s), (a g x).1 = ρ g x.1) ∧
        (∀ x, a 1 x = x) ∧
        (∀ g h x, a (g * h) x = a g (a h x)) := by
    refine ⟨fun g => (ρ g).toHomeomorph.subtype (hs g), fun _ _ => rfl, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      change ρ 1 x.val = x.val
      rw [map_one]
      rfl
    · intro g h x
      apply Subtype.ext
      change ρ (g * h) x.val = ρ g (ρ h x.val)
      rw [map_mul]
      rfl
  have disk : ∀ g v, v ∈ Metric.closedBall (0 : V) 1 ↔
      ρ g v ∈ Metric.closedBall (0 : V) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have sphere : ∀ g v, v ∈ Metric.sphere (0 : V) 1 ↔
      ρ g v ∈ Metric.sphere (0 : V) 1 := by
    simp
  exact ⟨disk, sphere, restrictAction _ disk, restrictAction _ sphere⟩
