import OMAStatements.S_mo_259686
import Mathlib

-- Problem: mo-259686
-- Upstream: https://mathoverflow.net/questions/259686
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_259686.main := by
  intro X
  constructor
  · intro h
    obtain ⟨⟨i, f⟩, hf⟩ := (h X (fun _ => Unit)).2 (fun x => ⟨x, ()⟩)
    have hi (x : X) : i = x := congrArg Sigma.fst (congrFun hf x)
    exact ⟨⟨i⟩, ⟨fun x y => (hi x).symm.trans (hi y)⟩⟩
  · rintro ⟨⟨x⟩, hs⟩ ι Y
    constructor
    · rintro ⟨i, f⟩ ⟨j, g⟩ h
      have hij : i = j := congrArg Sigma.fst (congrFun h x)
      subst j
      have hfg : f = g := by
        funext y
        exact eq_of_heq (Sigma.mk.inj (congrFun h y)).2
      subst g
      rfl
    · intro g
      refine ⟨⟨(g x).1, fun _ => (g x).2⟩, ?_⟩
      funext y
      exact congrArg g (hs.elim x y)
