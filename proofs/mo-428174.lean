import OMAStatements.S_mo_428174
import Mathlib

-- Problem: mo-428174
-- Upstream: https://mathoverflow.net/questions/428174
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped nonZeroDivisors NumberField
open Module

theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ m n v hv I b e d Z y
  let aOf (c : Fin n × Fin d → ℤ) (i : Fin n) : ↥(I i : Submodule (𝓞 K) K) :=
    ∑ j, c (i,j) • b i j
  let cOf (a : ∀ i, I i) (p : Fin n × Fin d) : ℤ :=
    (b p.1).repr (a p.1) p.2
  have ha (a : ∀ i, I i) : aOf (cOf a) = a := by
    funext i
    exact (b i).sum_repr (a i)
  have hc (c : Fin n × Fin d → ℤ) : cOf (aOf c) = c := by
    funext p
    simp [aOf, cOf, Finsupp.single_apply]
  have hcoord (c : Fin n × Fin d → ℤ) (r : Fin m × Fin d) :
      (Z.mulVec (fun p => (c p : ℚ))) r =
        e.repr ((∑ i, (aOf c i : K) • v i) r.1) r.2 := by
    simp only [Z, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, aOf, Submodule.coe_sum, AddSubgroupClass.coe_zsmul]
    simp only [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply, smul_mul_assoc,
      map_zsmul, Finsupp.smul_apply]
    simp only [zsmul_eq_mul, mul_comm]
  have heq (c : Fin n × Fin d → ℤ) :
      (∀ r, (Z.mulVec (fun p => (c p : ℚ))) r = e.repr (y r.1) r.2) ↔
        (∑ i, (aOf c i : K) • v i) = y := by
    constructor
    · intro h
      funext i
      apply e.repr.injective
      ext j
      exact (hcoord c (i,j)).symm.trans (h (i,j))
    · intro h r
      rw [hcoord, h]
  constructor
  · rintro ⟨a, ha'⟩
    refine ⟨cOf a, (heq _).2 (by rw [ha, ha']), ?_⟩
    intro c h
    have h' := (heq c).1 h
    rw [← ha'] at h'
    have hh : (fun i => (aOf c i : K)) = fun i => (a i : K) := by
      exact hv.fintypeLinearCombination_injective (by simpa [Fintype.linearCombination_apply] using h')
    have he : aOf c = a := by
      funext i
      exact Subtype.ext (congrFun hh i)
    rw [← hc c, he]
  · rintro ⟨c, h, _⟩
    exact ⟨aOf c, (heq c).1 h⟩
