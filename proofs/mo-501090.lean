import OMAStatements.S_mo_501090
import Mathlib

-- Problem: mo-501090
-- Upstream: https://mathoverflow.net/questions/501090
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_501090

theorem OMA.solution : type_of% @OMA.S_mo_501090.main := by
  let a := Circle.exp Real.pi
  have ha (x : Sphere2) : ((a, 1), x) ∈ deletedSphereᶜ := by
    intro h
    exact Circle.exp_pi_ne_one (congrArg Prod.fst (show (a, (1 : Circle)) = (1, 1) from h))
  let i : C(Sphere2, Complement) :=
    ⟨fun x => ⟨((a, 1), x), ha x⟩, (continuous_const.prodMk continuous_id).subtype_mk ha⟩
  let r : C(Complement, Sphere2) :=
    ⟨fun p => p.val.2, continuous_subtype_val.snd⟩
  refine ⟨i, r, rfl, ?_, ?_, ?_⟩
  · let p := PathConnectedSpace.somePath a 1
    exact ⟨{
      toFun := fun z => ((p z.1, 1), z.2)
      continuous_toFun := ((p.continuous.comp continuous_fst).prodMk continuous_const).prodMk
        continuous_snd
      map_zero_left := fun x => congrArg (fun t => ((t, (1 : Circle)), x)) p.source
      map_one_left := fun x => congrArg (fun t => ((t, (1 : Circle)), x)) p.target
    }⟩
  · intro Y _ g₁ g₂ h
    exact (ContinuousMap.Homotopic.refl r).comp h
  · intro x₀ h
    exact (ContinuousMap.Homotopic.refl r).comp h
