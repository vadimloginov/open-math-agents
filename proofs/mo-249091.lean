import OMAStatements.S_mo_249091
import Mathlib

-- Problem: mo-249091
-- Upstream: https://mathoverflow.net/questions/249091
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_249091.main := by
  constructor
  · intro G _ σ _
    let K := OMA.S_mo_249091.fixedSubgroup σ
    let f := fun g : G => g * (σ g)⁻¹
    have key (x y : G) : f x = f y ↔ x⁻¹ * y ∈ K := by
      change x * (σ x)⁻¹ = y * (σ y)⁻¹ ↔ σ (x⁻¹ * y) = x⁻¹ * y
      rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc,
        eq_inv_mul_iff_mul_eq]
    refine ⟨fun q => Quotient.liftOn' q f (fun x y h =>
      (key x y).mpr (QuotientGroup.leftRel_apply.mp h)), fun _ => rfl, ?_, ?_⟩
    · intro a b
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      exact fun h => QuotientGroup.eq.mpr ((key x y).mp h)
    · intro h g
      change h * g * (σ (h * g))⁻¹ = h * (g * (σ g)⁻¹) * (σ h)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]
  · intro G _ _ σ hl hr h
    exact Isometry.of_dist_eq fun x y => (hr _ (h * x) (h * y)).trans (hl h x y)
