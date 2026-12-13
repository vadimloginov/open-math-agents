import OMAStatements.S_mo_224628
import Mathlib

-- Problem: mo-224628
-- Upstream: https://mathoverflow.net/questions/224628
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_224628

open Matrix OMA.S_mo_224628

variable {n : ℕ} {R g : Matrix (Fin n) (Fin n) ℝ}

lemma energy (h : CompatibleMetric R g) (a : ℝ) (v : Fin n → ℝ) :
    let A := R - a • (1 : Matrix (Fin n) (Fin n) ℝ)
    dotProduct (A *ᵥ v) (g *ᵥ (A *ᵥ v)) = dotProduct v (g *ᵥ ((A ^ 2) *ᵥ v)) := by
  intro A
  have hg : gᵀ = g := h.1.1
  have hr : (g * R)ᵀ = g * R := h.2
  have ha : Aᵀ * g = g * A := by
    rw [transpose_mul, hg] at hr
    simp only [A, transpose_sub, transpose_smul, transpose_one, sub_mul, smul_mul,
      one_mul, mul_sub, Matrix.mul_smul, mul_one, hr]
  rw [← vecMul_transpose A v, ← dotProduct_mulVec, vecMul_transpose,
    mulVec_mulVec, ha, pow_two, ← mulVec_mulVec, ← mulVec_mulVec]

lemma jordan (h : CompatibleMetric R g) (a : ℝ) (v : Fin n → ℝ)
    (hz : ((R - a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2) *ᵥ v = 0) :
    (R - a • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = 0 := by
  by_contra hv
  have hp := h.1.2 _ hv
  rw [energy h a v, hz, mulVec_zero, dotProduct_zero] at hp
  exact lt_irrefl _ hp

end OMA.Aux_mo_224628

open Matrix OMA.Aux_mo_224628

theorem OMA.solution : type_of% @OMA.S_mo_224628.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n R g h
    refine ⟨jordan h, ?_⟩
    intro a b v hb hz
    by_contra hv
    rw [add_mulVec, smul_mulVec, one_mulVec, add_eq_zero_iff_eq_neg] at hz
    let A := R - a • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hn : 0 ≤ dotProduct (A *ᵥ v) (g *ᵥ (A *ᵥ v)) := by
      by_cases hw : A *ᵥ v = 0
      · simp [hw]
      exact (h.1.2 _ hw).le
    rw [energy h a v, hz, mulVec_neg, mulVec_smul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul] at hn
    exact (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hb) (h.1.2 v hv))).not_ge hn
  · rintro n R ⟨P, d, hd⟩
    have he : P.val * R = diagonal d * P.val := by
      rw [← hd, Matrix.mul_assoc (P.val * R), Units.inv_mul, Matrix.mul_one]
    refine ⟨P.valᵀ * P.val, ⟨?_, ?_⟩, ?_⟩
    · unfold Matrix.IsSymm
      rw [transpose_mul, transpose_transpose]
    · intro v hv
      have hw : P.val *ᵥ v ≠ 0 := by
        intro hz
        apply hv
        rw [← one_mulVec v, ← P.inv_val, ← mulVec_mulVec, hz, mulVec_zero]
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simpa using (dotProduct_self_star_pos_iff.mpr hw)
    · unfold Matrix.IsSymm
      rw [Matrix.mul_assoc, he, transpose_mul, transpose_mul, transpose_transpose,
        diagonal_transpose, Matrix.mul_assoc]
  · intro n hn
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hji : j ≠ i := by simp [i, j]
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j 1
    refine ⟨R, ?_⟩
    intro g h
    let v : Fin n → ℝ := fun _ => 1
    have hz : (R ^ 2) *ᵥ v = 0 := by
      simp [pow_two, R, hji]
    have hw := jordan h 0 v (by simpa using hz)
    simpa [R, single_mulVec, v] using congrFun hw i
