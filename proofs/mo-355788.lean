import OMAStatements.S_mo_355788
import Mathlib

-- Problem: mo-355788
-- Upstream: https://mathoverflow.net/questions/355788
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_355788.main := by
  intro F π _ _ φ hφ
  let A : MulAut φ.ker →* MulAut (Abelianization φ.ker) :=
    { toFun := fun e => e.abelianizationCongr
      map_one' := abelianizationCongr_refl
      map_mul' := fun e f => (abelianizationCongr_trans f e).symm }
  let g : F →* MulAut (Abelianization φ.ker) := A.comp MulAut.conjNormal
  have hg : φ.ker ≤ g.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    rintro ⟨k⟩
    change Abelianization.of ((⟨x, hx⟩ : φ.ker) * k * (⟨x, hx⟩ : φ.ker)⁻¹) =
      Abelianization.of k
    rw [map_mul, map_mul, map_inv, mul_comm _ (Abelianization.of k), mul_inv_cancel_right]
  let ρ := φ.liftOfSurjective hφ ⟨g, hg⟩
  have hρ (x : F) : ρ (φ x) = g x :=
    φ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hφ) ⟨g, hg⟩ x
  refine ⟨ρ, ?_, ?_⟩
  · intro x k
    rw [hρ]
    rfl
  · intro σ hσ
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    rw [hρ]
    apply MulEquiv.ext
    rintro ⟨k⟩
    exact hσ x k
