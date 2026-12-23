import OMAStatements.S_mo_486271
import Mathlib

-- ID: mo-486271
-- UTC: 2026-12-23T18:44:20Z
-- SHA: 84cc105c4af8b9637c8a2132cf4f6e8e5ba06f1a
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_486271.main := by
  intro A B D R S Q C _ _ _ _ _ _ _ u v i j det mean f
    dense du normMean cont rational cusp nonzero
  suffices moves : ∃ a b r, f (a * (a⁻¹ * u r * a)) b ≠ f a b by
    refine ⟨moves, ?_⟩
    intro invariant
    obtain ⟨a, b, r, h⟩ := moves
    apply h
    apply invariant
    simp [du]
  by_contra h
  push Not at h
  have realInv (a : A) (b : B) (r : R) : f (u r * a) b = f a b := by
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h a b r
  obtain ⟨a, b, hn⟩ := nonzero
  have finiteInv : (fun s => f a (v s * b)) = fun _ : S => f a b := by
    apply dense.equalizer (cont a b) continuous_const
    funext q
    exact (realInv a (v (j q) * b) (i q)).symm.trans (rational q a b)
  have constant : (fun r s => f (u r * a) (v s * b)) = fun _ _ => f a b := by
    funext r s
    exact (realInv a (v s * b) r).trans (congrFun finiteInv s)
  apply hn
  have hz := cusp a b
  rwa [constant, normMean] at hz
