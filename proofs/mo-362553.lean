import OMAStatements.S_mo_362553
import Mathlib

-- Problem: mo-362553
-- Upstream: https://mathoverflow.net/questions/362553
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_362553

theorem OMA.solution : type_of% @OMA.S_mo_362553.main := by
  intro n
  let L (A : Matrix.GeneralLinearGroup (Fin n) ℤ) : (Fin n → ℝ) →+ (Fin n → ℝ) :=
    { toFun := linearAction A
      map_zero' := Matrix.mulVec_zero _
      map_add' := Matrix.mulVec_add _ }
  have stable (A) : intLattice n ≤ (intLattice n).comap (L A) := by
    intro x hx
    change ∀ j, ∃ k : ℤ, x j = k at hx
    choose k hk using hx
    intro i
    refine ⟨∑ j, A.val i j * k j, ?_⟩
    change linearAction A x i = _
    simp [linearAction, Matrix.mulVec, dotProduct, hk]
  let F (A) := QuotientAddGroup.map (intLattice n) (intLattice n) (L A) (stable A)
  let c : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have unit (x : Torus n) : F 1 x = x := by
    refine QuotientAddGroup.induction_on x fun y => ?_
    change QuotientAddGroup.mk ((c 1).mulVec y) = (QuotientAddGroup.mk y : Torus n)
    rw [map_one, Matrix.one_mulVec]
  have prod (A B) (x : Torus n) : F (A * B) x = F A (F B x) := by
    refine QuotientAddGroup.induction_on x fun y => ?_
    change (QuotientAddGroup.mk ((c (A.val * B.val)).mulVec y) : Torus n) =
      QuotientAddGroup.mk ((c A.val).mulVec ((c B.val).mulVec y))
    rw [map_mul, Matrix.mulVec_mulVec]
  let φ (A : Matrix.GeneralLinearGroup (Fin n) ℤ) : Torus n ≃+ Torus n :=
    { toFun := F A
      invFun := F A⁻¹
      left_inv := fun x => by rw [← prod, inv_mul_cancel, unit]
      right_inv := fun x => by rw [← prod, mul_inv_cancel, unit]
      map_add' := map_add (F A) }
  refine ⟨φ, AddEquiv.ext unit, fun A B => AddEquiv.ext (prod A B), fun _ _ => rfl, ?_⟩
  intro A
  apply (QuotientAddGroup.isQuotientMap_mk (intLattice n)).continuous_iff.mpr
  change Continuous (QuotientAddGroup.mk ∘ linearAction A : (Fin n → ℝ) → Torus n)
  apply (QuotientAddGroup.isQuotientMap_mk (intLattice n)).continuous.comp
  apply continuous_pi
  intro i
  simp only [linearAction, Matrix.mulVec, dotProduct]
  fun_prop
