import OMAStatements.S_mo_224142
import Mathlib

-- Problem: mo-224142
-- Upstream: https://mathoverflow.net/questions/224142
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter Topology Module in
theorem OMA.solution : type_of% @OMA.S_mo_224142.main := by
  intro E L _ _ _ _ _ _ B A μ D x hB hR hμ hD hcurve
  have hmem : ∀ v, v ∈ OMA.S_mo_224142.linearFiber D ↔ ∀ ξ, D ξ v = 0 := by
    intro v
    simp [OMA.S_mo_224142.linearFiber, Submodule.mem_iInf]
  have P1 : ∀ (γ : ℝ → E) (v : E), γ 0 = x → HasDerivAt γ v 0 →
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ η, μ η (γ t) = μ η x) → v ∈ OMA.S_mo_224142.linearFiber D := by
    intro γ v h0 hγ hev
    rw [hmem]
    intro η
    have h1 : HasFDerivAt (μ η) (D η) (γ 0) := h0 ▸ hμ η
    have hc : HasDerivAt (μ η ∘ γ) (D η v) 0 := h1.comp_hasDerivAt 0 hγ
    have hc2 : HasDerivAt (μ η ∘ γ) 0 0 :=
      (hasDerivAt_const (0:ℝ) (μ η x)).congr_of_eventuallyEq
        (hev.mono fun t ht => by simp [Function.comp, ht η])
    exact hc.unique hc2
  have P2 : OMA.S_mo_224142.linearFiber D = B.orthogonal (LinearMap.range A) := by
    ext v
    rw [hmem, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro h n ⟨ξ, rfl⟩
      rw [← hD]; exact h ξ
    · intro h ξ
      rw [hD]; exact h _ ⟨ξ, rfl⟩
  refine ⟨P1, P2, ?_, ?_, ?_⟩
  · rw [P2]; exact LinearMap.BilinForm.orthogonal_orthogonal hB hR _
  · rintro _ ⟨η, rfl⟩
    obtain ⟨γ, h0, hγ, hev⟩ := hcurve η
    exact P1 γ _ h0 hγ hev
  · rw [P2, LinearMap.BilinForm.finrank_orthogonal hB]
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := Submodule.finrank_le (LinearMap.range A)
    omega
