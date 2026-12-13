import OMAStatements.S_mo_374196
import Mathlib

-- Problem: mo-374196
-- Upstream: https://mathoverflow.net/questions/374196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_374196

theorem OMA.solution : type_of% @OMA.S_mo_374196.main := by
  constructor
  · have avoid (f g : PlanarCurve × PlanarCurve → PlanarCurve)
        (hf : Continuous f) (hg : Continuous g) (a : unitInterval) :
        IsOpen {p | f p a ∉ Set.range (g p)} := by
      let bad : Set ((PlanarCurve × PlanarCurve) × unitInterval) :=
        {x | g x.1 x.2 = f x.1 a}
      have hc : IsClosed bad :=
        isClosed_eq ((hg.comp continuous_fst).eval continuous_snd)
          ((hf.comp continuous_fst).eval continuous_const)
      have he : {p | f p a ∉ Set.range (g p)} = (Prod.fst '' bad)ᶜ := by
        ext p
        simp [bad, Set.mem_range]
      rw [he]
      exact (isClosedMap_fst_of_compactSpace bad hc).isOpen_compl
    exact (avoid Prod.fst Prod.snd continuous_fst continuous_snd 0).inter
      ((avoid Prod.fst Prod.snd continuous_fst continuous_snd 1).inter
        ((avoid Prod.snd Prod.fst continuous_snd continuous_fst 0).inter
          (avoid Prod.snd Prod.fst continuous_snd continuous_fst 1)))
  · exact ⟨fun p => JoinedIn.refl p.property, fun h => JoinedIn.symm h,
      fun h k => JoinedIn.trans h k⟩
