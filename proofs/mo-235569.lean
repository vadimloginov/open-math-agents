import OMAStatements.S_mo_235569
import Mathlib

-- Problem: mo-235569
-- Upstream: https://mathoverflow.net/questions/235569
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_235569.main := by
  intro A _ α β
  have classify (σ τ : A ≃+* A) :
      (∃ f : A ≃+ A,
          (∀ a x : A, f (a * x) = a * f x) ∧
          (∀ x b : A, f (x * σ b) = f x * τ b)) ↔
        (∃ u : Aˣ, ∀ b : A, τ b = (↑u⁻¹ : A) * σ b * (u : A)) := by
    constructor
    · rintro ⟨f, hl, hr⟩
      have hf (x : A) : f x = x * f 1 := by simpa using hl x 1
      obtain ⟨v, hv⟩ := f.surjective 1
      have hvu : v * f 1 = 1 := (hf v).symm.trans hv
      have huv : f 1 * v = 1 := by
        apply f.injective
        rw [hl, hv, mul_one]
      refine ⟨⟨f 1, v, huv, hvu⟩, fun b => ?_⟩
      change τ b = v * σ b * f 1
      have h : σ b * f 1 = f 1 * τ b := by
        rw [← hf]
        simpa using hr 1 b
      rw [mul_assoc, h, ← mul_assoc, hvu, one_mul]
    · rintro ⟨u, hu⟩
      refine ⟨{ toFun := fun x => x * (u : A)
                invFun := fun x => x * (↑u⁻¹ : A)
                left_inv := fun x => by simp [mul_assoc]
                right_inv := fun x => by simp [mul_assoc]
                map_add' := fun x y => add_mul x y _ }, ?_, ?_⟩
      · exact fun a x => mul_assoc a x _
      · intro x b
        change x * σ b * (u : A) = x * (u : A) * τ b
        rw [hu]
        simp [← mul_assoc]
  refine ⟨classify α β, classify (RingEquiv.refl A) α, ?_⟩
  dsimp only
  refine ⟨fun x c y => by rw [map_mul, mul_assoc], fun a x y => mul_assoc a x _,
    fun x y b => by rw [map_mul, mul_assoc], ?_⟩
  intro M _ B h
  refine ⟨B.flip 1, ?_, ?_⟩
  · intro x y
    change B (x * α y) 1 = B x y
    rw [h, mul_one]
  · intro g hg
    ext x
    simpa using hg x 1
