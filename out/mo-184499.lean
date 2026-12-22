import OMAStatements.S_mo_184499
import Mathlib
-- ID: mo-184499
-- UTC: 2026-12-22T19:52:29Z
-- SHA: fcc2dd601a0c65942a14ebc9213215c953df9490
-- Model: GPT-6

open Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184499.main) := by
  intro h
  let ρ : Representation ℝ ℂˣ ℂ :=
    { toFun := fun g => LinearMap.mul ℝ ℂ (g : ℂ)
      map_one' := by ext z; simp
      map_mul' := by intros; ext z; simp [mul_assoc] }
  have hir : OMA.S_mo_184499.IsIrred ρ := by
    refine ⟨inferInstance, fun W hw => ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    right
    apply top_unique
    intro z _
    by_cases hz : z = 0
    · exact hz.symm ▸ W.zero_mem
    have H := hw (Units.mk0 (z / v) (div_ne_zero hz hv0)) v hv
    change z / v * v ∈ W at H
    rwa [div_mul_cancel₀ _ hv0] at H
  let P : Submodule ℝ (ℂ →ₗ[ℝ] ℂ) :=
    { carrier := {f | f I = I * f 1}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg
        change f I = I * f 1 at hf
        change g I = I * g 1 at hg
        simp [hf,hg,mul_add]
      smul_mem' := by
        intro r f hf
        change f I = I * f 1 at hf
        simp [hf, mul_left_comm] }
  have ht : P = ⊤ := by
    apply h ℝ ℂˣ ℂ ρ hir P
    · intro g f hf
      change f I = I * f 1 at hf
      change (g : ℂ) * f I = I * ((g : ℂ) * f 1)
      rw [hf, mul_left_comm]
    · change I = I * 1
      simp
  have hm : ofRealCLM.toLinearMap ∘ₗ reCLM.toLinearMap ∈ P := by rw [ht]; trivial
  change ((I.re : ℝ) : ℂ) = I * (((1 : ℂ).re : ℝ) : ℂ) at hm
  simp at hm
  exact I_ne_zero hm.symm
