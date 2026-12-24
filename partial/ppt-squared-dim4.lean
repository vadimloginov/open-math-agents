import OMAStatements.S_ppt_squared_dim4
import Mathlib
-- ID: ppt-squared-dim4
-- UTC: 2026-12-24T11:02:41Z
-- Source: 8b3e94aa4b81901dd792b3923381e767aa762e09
-- Upstream: dd54262672d7fe357152c5bf3af3fb2f39b598a7
-- Model: unknown
-- The contraction preserves PPT. Separability of the contracted matrix remains open.
open OMA.S_ppt_squared_dim4 Matrix
open scoped ComplexOrder Kronecker

set_option maxHeartbeats 1500000 in
theorem OMA.partial_1 (Φ Ψ : M4 →ₗ[ℂ] M4)
    (h : (choi Φ).PosSemidef) (g : IsPPT Ψ) : IsPPT (Ψ.comp Φ) := by
  let D : Matrix (Fin 4 × Fin 4) ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) ℂ :=
    fun p q => if q.1.1 = p.1 ∧ q.2.2 = p.2 ∧ q.2.1 = q.1.2 then 1 else 0
  have contract (C : M16) (hc : C.PosSemidef) :
      (show M16 from fun p q => ∑ a, ∑ b, choi Φ (p.1,a) (q.1,b) *
        C (a,p.2) (b,q.2)).PosSemidef := by
    have e : D * (choi Φ ⊗ₖ C) * Dᴴ = (show M16 from fun p q =>
        ∑ a, ∑ b, choi Φ (p.1,a) (q.1,b) * C (a,p.2) (b,q.2)) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      simp [D, Fintype.sum_prod_type, ite_mul, mul_ite, 
        ite_and, Finset.sum_ite_irrel, apply_ite (starRingEnd ℂ)]
    rw [← e]
    exact (h.kronecker hc).mul_mul_conjTranspose_same D
  have expand (X : M4) (j l : Fin 4) :
      Ψ X j l = ∑ a, ∑ b, X a b * choi Ψ (a,j) (b,l) := by
    conv => lhs; rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e : Matrix.single a b (X a b) = X a b • (Matrix.single a b 1 : M4) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul]
    rfl
  constructor
  · convert contract _ g.1 using 1
    ext ⟨i,j⟩ ⟨k,l⟩
    exact expand _ j l
  · convert contract _ g.2 using 1
    ext ⟨i,j⟩ ⟨k,l⟩
    exact expand _ l j
#print axioms OMA.partial_1
