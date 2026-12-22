import OMAStatements.S_mo_284408
import Mathlib

-- ID: mo-284408
-- UTC: 2026-12-22T18:59:33Z
-- SHA: 0c296f6f3b461f6a87a099bfaff990c0e8506bc1
-- Upstream: 56f52ccbb1da8f255665ebc67cfeecbf6b7734eb
-- Model: GPT-6
-- It remains to show that both real suprema are rational.

open OMA.S_mo_284408 CircleDeg1Lift

theorem OMA.partial_1 (w : FreeGroup Bool) (r s : ℝ) :
    ∃ a b : ℝ, IsLUB (wordValues w (conjugateToRotation r) (conjugateToRotation s)) a ∧
      IsLUB (wordValues w (fun f => f.val.translationNumber = r)
        (fun f => f.val.translationNumber = s)) b ∧ a ≤ b := by
  let A := wordValues w (conjugateToRotation r) (conjugateToRotation s)
  let B := wordValues w (fun f => f.val.translationNumber = r)
    (fun f => f.val.translationNumber = s)
  have conj (x : ℝ) (f : CircleDeg1Liftˣ) (h : conjugateToRotation x f) :
      f.val.translationNumber = x := by
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    rw [← translationNumber_translate x, ← hc]
    exact (translationNumber_conj_eq c f.val).symm
  have sub : A ⊆ B := by
    rintro t ⟨ρ, h, k, e⟩
    exact ⟨ρ, conj _ _ h, conj _ _ k, e⟩
  have ne : A.Nonempty := by
    let ρ := FreeGroup.lift (fun i : Bool => translate (Multiplicative.ofAdd (if i then s else r)))
    refine ⟨_, ρ, ?_, ?_, rfl⟩ <;> simp [ρ, conjugateToRotation] <;> exact ⟨1, by simp⟩
  have bound (u : FreeGroup Bool) : ∃ C : ℝ, ∀ ρ : FreeGroup Bool →* CircleDeg1Liftˣ,
      (ρ (FreeGroup.of false)).val.translationNumber = r →
      (ρ (FreeGroup.of true)).val.translationNumber = s →
      (ρ u).val.translationNumber ≤ C := by
    induction u using FreeGroup.induction_on with
    | C1 => exact ⟨0, fun ρ _ _ => by rw [map_one, Units.val_one, translationNumber_one]⟩
    | of i =>
      cases i
      · exact ⟨r, fun _ h _ => h.le⟩
      · exact ⟨s, fun _ _ h => h.le⟩
    | inv_of i _ =>
      refine ⟨-(if i then s else r), fun ρ h k => ?_⟩
      rw [map_inv, translationNumber_units_inv]
      cases i <;> simp [h, k]
    | mul x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b + 2, fun ρ h k => ?_⟩
      rw [map_mul, Units.val_mul]
      apply translationNumber_le_of_le_add
      intro z
      change (ρ x).val ((ρ y).val z) ≤ _
      linarith [(ρ x).val.map_lt_add_translationNumber_add_one ((ρ y).val z),
        (ρ y).val.map_lt_add_translationNumber_add_one z, ha ρ h k, hb ρ h k]
  obtain ⟨C, hC⟩ := bound w
  have bd : BddAbove B := by
    refine ⟨C, ?_⟩
    rintro _ ⟨ρ, h, k, rfl⟩
    exact hC ρ h k
  exact ⟨sSup A, sSup B, isLUB_csSup ne (bd.mono sub),
    isLUB_csSup (ne.mono sub) bd, csSup_le_csSup bd ne sub⟩
