import OMAStatements.S_mo_258134
import Mathlib

-- Problem: mo-258134
-- Upstream: https://mathoverflow.net/questions/258134
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped RealInnerProductSpace
open OMA.S_mo_258134

theorem OMA.solution : type_of% @OMA.S_mo_258134.main := by
  intro H _ _ K hK f
  constructor
  · intro u hu
    let : Nonempty K := ⟨⟨u, hu⟩⟩
    have low (v : K) : (⨅ w : K, ‖f - w‖) ≤ ‖f - v‖ :=
      ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ v
    have key (v : H) : energy f u ≤ energy f v ↔ ‖f - u‖ ≤ ‖f - v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real]
      unfold energy
      constructor <;> intro h <;> linarith
    simp only [key, ← sub_nonpos (a := ⟪f, _⟫) (b := ⟪u, _⟫), ← inner_sub_left]
    rw [← norm_eq_iInf_iff_real_inner_le_zero hK hu]
    constructor
    · intro he v hv
      exact he.le.trans (low ⟨v, hv⟩)
    · intro h
      exact le_antisymm (le_ciInf fun v => h v v.property) (low ⟨u, hu⟩)
  · intro u hu v hv h₁ h₂
    have h := h₁ v hv
    have g := h₂ u hu
    rw [← neg_sub v u, inner_neg_right, inner_neg_right] at g
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    apply le_antisymm _ real_inner_self_nonneg
    rw [inner_sub_left, ← neg_sub v u, inner_neg_right, inner_neg_right]
    linarith
