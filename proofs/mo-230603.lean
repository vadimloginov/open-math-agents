import OMAStatements.S_mo_230603
import Mathlib

-- Problem: mo-230603
-- Upstream: https://mathoverflow.net/questions/230603
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Topology


theorem OMA.solution : type_of% @OMA.S_mo_230603.main := by
  intro M Mt E F Γ _ _ _ _ _ _ p hp deck D hD
  have rep : ∀ (s : Mt → E) (x : Mt), ∃ t : M → E, s =ᶠ[𝓝 x] t ∘ p := by
    intro s x
    obtain ⟨e, hx, he⟩ := hp x
    refine ⟨s ∘ e.symm, ?_⟩
    rw [he]
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact congrArg s (e.left_inv hy).symm
  choose r hr using rep
  let L := fun (s : Mt → E) (x : Mt) => D (r s x) (p x)
  have evalL (s : Mt → E) (x : Mt) (t : M → E) (h : s =ᶠ[𝓝 x] t ∘ p) :
      L s x = D t (p x) := by
    apply hD (r s x) t (p x)
    rw [← hp.map_nhds_eq x]
    exact (hr s x).symm.trans h
  refine ⟨L, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s t x h
    exact evalL s x (r t x) (h.trans (hr t x))
  · intro s
    funext x
    exact evalL _ x s EventuallyEq.rfl
  · intro g s x
    rw [evalL _ x (r s (g • x)) ?_, ← deck g x]
    have hc : Tendsto (fun y : Mt => g • y) (𝓝 x) (𝓝 (g • x)) :=
      (continuous_const_smul g).continuousAt
    filter_upwards [hc.eventually (hr s (g • x))] with y hy
    change s (g • y) = r s (g • x) (p (g • y)) at hy
    rw [deck g y] at hy
    exact hy
  · rintro T ⟨ht, hl, _⟩
    funext s x
    exact (ht s _ x (hr s x)).trans (congrFun (hl (r s x)) x)
