import OMAStatements.S_mo_501373
import Mathlib

-- Problem: mo-501373
-- Upstream: https://mathoverflow.net/questions/501373
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory TensorProduct
open scoped TensorProduct


theorem OMA.solution : type_of% @OMA.S_mo_501373.main := by
  refine ⟨?_, ?_⟩
  · intro Y _ _ _ _ _
    refine ⟨fun x y => ?_⟩
    have key : ∀ z : Y, z = 0 := by
      intro z
      have hc : Continuous (fun c : ℂ => c • z) := continuous_id.smul continuous_const
      have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℂ) hc (x := 1) (y := 0)
      simpa using this
    rw [key x, key y]
  · intro C _ r D
    let φ : ∀ i, (D.B i ⊗[D.A i] (Fin r → D.A i)) ≃+ (Fin r → D.B i) := fun i =>
      (TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r)).toAddEquiv
    have hφ : ∀ i (b : D.B i) (v : Fin r → D.A i),
        φ i (b ⊗ₜ[D.A i] v) = fun l => algebraMap (D.A i) (D.B i) (v l) * b := by
      intro i b v
      funext l
      simp [φ, Algebra.smul_def]
    let iso : D.extended ≅ D.topological := NatIso.ofComponents
      (fun i => (((D.e i).symm.trans (φ i)).trans (D.t i)).toAddCommGrpIso) (by
        intro i j f
        ext x
        obtain ⟨z, rfl⟩ := (D.e i).surjective x
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul b v =>
          simp only [CategoryTheory.comp_apply]
          simp [AddEquiv.toAddCommGrpIso, D.changeE, D.changeT, hφ]
          funext l
          simp [OMA.S_mo_501373.act, D.compat, map_sum, Finset.sum_mul, mul_assoc]
        | add a c ha hc =>
          simp only [map_add] at ha hc ⊢
          rw [ha, hc])
    refine ⟨iso, ?_, ?_⟩
    · intro i b v
      simp [iso, AddEquiv.toAddCommGrpIso, hφ]
    · intro T _ F
      exact ⟨F.mapIso iso⟩
