import OMAStatements.S_mo_424624
import Mathlib

-- Problem: mo-424624
-- Upstream: https://mathoverflow.net/questions/424624
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_424624.main := by
  intro N A _ _ T hN hcomm
  let c (x : N) : T →* T :=
    { toFun := fun t => ⟨x⁻¹ * t.1 * x, by
        simpa only [inv_inv] using hN.conj_mem t.1 t.2 x⁻¹⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        simp [mul_assoc] }
  let f : N →* Function.End (T →* A) :=
    { toFun := fun x ξ => ξ.comp (c x)
      map_one' := by
        funext ξ
        apply MonoidHom.ext
        intro t
        change ξ (c 1 t) = ξ t
        apply congrArg ξ
        apply Subtype.ext
        simp [c]
      map_mul' := by
        intro x y
        funext ξ
        apply MonoidHom.ext
        intro t
        change ξ (c (x * y) t) = ξ (c y (c x t))
        apply congrArg ξ
        apply Subtype.ext
        simp [c, mul_assoc] }
  have hk : T ≤ f.ker := by
    intro x hx
    change f x = 1
    funext ξ
    apply MonoidHom.ext
    intro t
    change ξ (c x t) = ξ t
    apply congrArg ξ
    change (⟨x, hx⟩ : T)⁻¹ * t * ⟨x, hx⟩ = t
    rw [mul_assoc, hcomm t, inv_mul_cancel_left]
  let g := QuotientGroup.lift T f hk
  refine ⟨{ smul := fun w ξ => g w ξ
            one_smul := by intro ξ; change g 1 ξ = ξ; rw [map_one]; rfl
            mul_smul := by
              intro u v ξ
              change g (u * v) ξ = g u (g v ξ)
              rw [map_mul]
              rfl }, ?_⟩
  intro x ξ t
  rfl
