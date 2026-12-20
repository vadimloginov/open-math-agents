import OMAStatements.S_mo_23448
import Mathlib

-- Problem: mo-23448
-- Upstream: https://mathoverflow.net/questions/23448
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory HomologicalComplex TensorProduct


open OMA.S_mo_23448

theorem OMA.solution : type_of% @OMA.S_mo_23448.main := by
  intro k _ _
  constructor
  · intro S T h h' φ n
    have eq : connection h n ≫ homologyMap φ.τ₁ (n+1) =
        homologyMap φ.τ₃ n ≫ connection h' n :=
      HomologicalComplex.HomologySequence.δ_naturality φ h h' n (n+1) rfl
    refine ⟨eq, ?_⟩
    rintro x _ rfl hx
    rw [← ModuleCat.comp_apply, ← eq, ModuleCat.comp_apply, hx, map_zero]
  · intro A L _ _ _ _ _ _ _ _
    have : Algebra.FormallyEtale A L :=
      Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
    refine ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L, fun a => ?_⟩
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
