import OMAStatements.S_mo_286155
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

-- ID: mo-286155
-- UTC: 2026-12-26T12:53:23Z
-- Source: 314fc637b84a349c4f7be6ad7546d842f45bc7ba
-- Model: GPT-6
-- If at most one mirror is transverse to v, one of the opposite rays is free.
-- This leaves configurations with at least two transverse mirrors in every
-- direction, where a proof may need to follow reflected rays.
open OMA.S_mo_286155

theorem OMA.partial_1 {n : ℕ} (M : Fin n → Mirror) (p v : Point)
    (hv : v ≠ (0, 0))
    (unique : ∀ i j, v.1 * (M i).tangent.2 ≠ v.2 * (M i).tangent.1 →
      v.1 * (M j).tangent.2 ≠ v.2 * (M j).tangent.1 → i = j) :
    ∃ d : Point, d ≠ (0, 0) ∧ Escapes M ⟨p, d⟩ := by
  by_cases h : ∀ i t, ¬ Hit ⟨p, v⟩ (M i) t
  · exact ⟨v, hv, .free _ hv h⟩
  push Not at h
  obtain ⟨i, t, ht, ⟨a, _, _, ha⟩, hi⟩ := h
  have hn : -v ≠ (0, 0) := by
    intro he
    apply hv
    exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst he : -v.1 = 0)) (neg_eq_zero.mp (congrArg Prod.snd he : -v.2 = 0))
  refine ⟨-v, hn, .free _ hn ?_⟩
  rintro j u ⟨hu, ⟨b, _, _, hb⟩, hj⟩
  have hij := unique i j hi (by simpa using hj)
  subst j
  simp only [advance, Prod.mk.injEq, Prod.fst_neg, Prod.snd_neg] at ha hb
  change v.1 * (M i).tangent.2 ≠ v.2 * (M i).tangent.1 at hi
  apply hi
  apply mul_left_cancel₀ (show t + u ≠ 0 from (add_pos ht hu).ne')
  linear_combination (M i).tangent.2 * (ha.1 - hb.1) - (M i).tangent.1 * (ha.2 - hb.2)

