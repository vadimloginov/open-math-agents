import OMAStatements.S_mo_458760
import Mathlib

-- Problem: mo-458760
-- Upstream: https://mathoverflow.net/questions/458760
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_458760
open OMA.S_mo_458760

lemma build {L B : ℝ} (a b : Set.Icc (0 : ℝ) L)
    (lo : ∀ t, a ≤ t) (hi : ∀ t, t ≤ b)
    (u : Set.Icc (0 : ℝ) L → ℝ) (hc : Continuous u) (hm : Monotone u)
    (ha : u a = 0) (hb : u b = B) :
    ∃ h : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) B,
      Reparam L B h ∧ ∀ t, (h t : ℝ) = u t := by
  have bounds (t) : u t ∈ Set.Icc (0 : ℝ) B :=
    ⟨ha ▸ hm (lo t), hb ▸ hm (hi t)⟩
  refine ⟨fun t => ⟨u t, bounds t⟩, ⟨hc.subtype_mk bounds, fun _ _ h => hm h, ?_⟩,
    fun _ => rfl⟩
  intro y
  let : PreconnectedSpace (Set.Icc (0 : ℝ) L) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨x, hx⟩ := intermediate_value_univ a b hc (show y.val ∈ Set.Icc (u a) (u b) by
    rw [ha, hb]
    exact y.property)
  exact ⟨x, Subtype.ext hx⟩

end OMA.Aux_mo_458760

open OMA.S_mo_458760 OMA.Aux_mo_458760

theorem OMA.solution : type_of% @OMA.S_mo_458760.main := by
  refine ⟨fun _ _ => ⟨continuous_id, monotone_id, Function.surjective_id⟩, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ f g hf hg
    exact ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1, hg.2.2.comp hf.2.2⟩
  · intro L B hL hB
    obtain ⟨f, hf, _⟩ := build (B := B) (L := L) ⟨0, le_rfl, hL.le⟩ ⟨L, hL.le, le_rfl⟩
      (fun t => t.property.1) (fun t => t.property.2)
      (fun t => B / L * t.val) (continuous_const.mul continuous_subtype_val)
      (fun _ _ h => mul_le_mul_of_nonneg_left h (div_nonneg hB.le hL.le))
      (mul_zero _) (div_mul_cancel₀ B hL.ne')
    exact ⟨f, hf⟩
  · intro L B hL hB f g hf hg s hs ht
    let a : Set.Icc (0 : ℝ) L := ⟨0, le_rfl, hL.le⟩
    let b : Set.Icc (0 : ℝ) L := ⟨L, hL.le, le_rfl⟩
    have ends (u) (hu : Reparam L B u) : (u a).val = 0 ∧ (u b).val = B := by
      obtain ⟨x, hx⟩ := hu.2.2 ⟨0, le_rfl, hB.le⟩
      obtain ⟨y, hy⟩ := hu.2.2 ⟨B, hB.le, le_rfl⟩
      have ha := hu.2.1 (show a ≤ x from x.property.1)
      have hb := hu.2.1 (show y ≤ b from y.property.2)
      rw [hx] at ha
      rw [hy] at hb
      exact ⟨le_antisymm ha (u a).property.1, le_antisymm (u b).property.2 hb⟩
    apply build a b (fun t => t.property.1) (fun t => t.property.2)
      (fun t => (1 - s) * (f t).val + s * (g t).val)
    · exact (continuous_const.mul (continuous_subtype_val.comp hf.1)).add
        (continuous_const.mul (continuous_subtype_val.comp hg.1))
    · intro x y h
      exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.1 h) (sub_nonneg.mpr ht))
        (mul_le_mul_of_nonneg_left (hg.2.1 h) hs)
    · simp [(ends f hf).1, (ends g hg).1]
    · simp only [(ends f hf).2, (ends g hg).2]
      ring
