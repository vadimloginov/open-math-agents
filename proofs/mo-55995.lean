import OMAStatements.S_mo_55995
import Mathlib

-- Problem: mo-55995
-- Upstream: https://mathoverflow.net/questions/55995
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_55995.main := by
  intro G _
  have hval : ∀ a b : G, (a * b).1.1 = a.1.1 * b.1.1 := fun a b => rfl
  refine ⟨fun g => ?_, ?_⟩
  · have hp : g.1.1.det ^ Fintype.card G = 1 := by
      have h1 : g ^ Fintype.card G = 1 := pow_card_eq_one
      have h2 : (g ^ Fintype.card G).1.1 = g.1.1 ^ Fintype.card G := by
        simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
      rw [← Matrix.det_pow, ← h2, h1]
      simp
    refine ⟨hp, ?_⟩
    have h3 : ‖g.1.1.det‖ ^ Fintype.card G = 1 := by
      rw [← norm_pow, hp, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h3
  · refine ⟨∑ g : G, g.1.1.conjTranspose * g.1.1, ?_, ?_, ?_⟩
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
    · intro v hv
      have hsum : star v ⬝ᵥ (∑ g : G, g.1.1.conjTranspose * g.1.1).mulVec v =
          ∑ g : G, star v ⬝ᵥ (g.1.1.conjTranspose * g.1.1).mulVec v := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
      have hpos : 0 < star v ⬝ᵥ (∑ g : G, g.1.1.conjTranspose * g.1.1).mulVec v := by
        rw [hsum]
        refine Finset.sum_pos' (fun g _ =>
          (Matrix.posSemidef_conjTranspose_mul_self g.1.1).dotProduct_mulVec_nonneg v) ⟨1, Finset.mem_univ _, ?_⟩
        have : ((1 : G).1.1.conjTranspose * (1 : G).1.1) = 1 := by simp
        rw [this, Matrix.one_mulVec]
        exact Matrix.dotProduct_star_self_pos_iff.2 hv
      exact (Complex.lt_def.1 hpos).1
    · intro h
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
      simp only [Equiv.coe_mulRight, hval, Matrix.conjTranspose_mul, Matrix.mul_assoc]
