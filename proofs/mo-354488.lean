import OMAStatements.S_mo_354488
import Mathlib

-- Problem: mo-354488
-- Upstream: https://mathoverflow.net/questions/354488
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CongruenceSubgroup


theorem OMA.solution : type_of% @OMA.S_mo_354488.main := by
  intro K _ _ V U W _ _ _ _ _ _ _ _ D E pull push a b t s attached hV hW hD hpp hpp' hE hD' hb ht hs hwt
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let φ : W →ₗ[K] V ⧸ D := D.mkQ ∘ₗ (LinearMap.fst K V U ∘ₗ pull)
  have hφ : ∀ w, φ w = D.mkQ (pull w).1 := fun w => rfl
  have hker : E = LinearMap.ker φ := by
    ext w
    simp only [LinearMap.mem_ker, hφ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · exact hE w
    · intro h
      have h1 := hD' (pull w) h
      rw [hpp] at h1
      have := E.smul_mem (2 : K)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective D q
    refine ⟨(2 : K)⁻¹ • push (v, 0), ?_⟩
    rw [hφ, map_smul, hpp', smul_smul, inv_mul_cancel₀ h2, one_smul]
    rfl
  let i : (W ⧸ E) ≃ₗ[K] (V ⧸ D) :=
    (Submodule.quotEquivOfEq E _ hker).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)
  have hi : ∀ w, i (E.mkQ w) = D.mkQ (pull w).1 := fun w => rfl
  have hq : Module.finrank K (V ⧸ D) = 2 := by
    have := Submodule.finrank_quotient_add_finrank D
    omega
  have hE20 : Module.finrank K E = 20 := by
    have := Submodule.finrank_quotient_add_finrank E
    rw [i.finrank_eq] at this
    omega
  have heq : ∀ g x, i (s g x) = t g (i x) := by
    intro g x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective E x
    have e1 := hs g w
    have e2 := ht g (pull w).1
    simp only [Submodule.mkQ_apply] at e1 e2 hi
    rw [e1, hi, hi, hb, e2]
  refine ⟨hE20, hq, ⟨i, hi, heq⟩, ?_⟩
  obtain ⟨N, f, ρ, hN, hf, hat, e, he⟩ := hwt hE20
  exact ⟨N, f, ρ, hN, hf, hat, e.trans i, fun g x => by
    simp only [LinearEquiv.trans_apply, he, heq]⟩
