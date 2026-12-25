import OMAStatements.S_mo_514894
import Mathlib
-- ID: mo-514894
-- UTC: 2026-12-25T22:12:29Z
-- SHA: c63ad4677458bf2dd7359c5cbefc114c4fe9ed3a
-- Model: GPT-6
-- The PL forgetful map exists continuously. The two homotopy equivalences remain open here.
open OMA.S_mo_514894
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

theorem OMA.partial_1 (d : ℕ) (b : M → Bary) (c : N → Bary) :
    let P := Flat d b c true
    let T := Flat d b c false
    letI : TopologicalSpace (SpaceOf P) := RealizationTopology P
    letI : TopologicalSpace (SpaceOf T) := RealizationTopology T
    ∃ j : C(SpaceOf P, SpaceOf T),
      ∀ k f (h : P k f), ∃ h' : T k f, ∀ t, j (Cell P k f h t) = Cell T k f h' t := by
  intro P T
  let : TopologicalSpace (SpaceOf P) := RealizationTopology P
  let : TopologicalSpace (SpaceOf T) := RealizationTopology T
  have inc : ∀ k f, P k f → T k f := by
    intro k f h
    refine ⟨h.1, ?_⟩
    intro x t
    obtain ⟨U,W,e,a,r,s,u,v,w,_⟩ := h.2 x t
    exact ⟨U,W,e,a,r,s,u,v,w,by simp⟩
  let F : Marked P → Marked T := fun a =>
    ⟨a.1, ⟨a.2.1.val, inc _ _ a.2.1.property⟩, a.2.2⟩
  let J : SpaceOf P → SpaceOf T := Quot.lift (fun a => Quot.mk (Glue T) (F a))
    (fun a a' h => Quot.sound (show Glue T (F a) (F a') from h))
  refine ⟨⟨J, ?_⟩, fun k f h => ⟨inc k f h, fun _ => rfl⟩⟩
  apply continuous_generateFrom_iff.mpr
  intro S hS
  apply TopologicalSpace.GenerateOpen.basic
  exact fun k f h => hS k f (inc k f h)

omit [TopologicalSpace M] [TopologicalSpace N] in
theorem OMA.partial_2 (P T : Rule M N) (h : Compare P T false) : Compare P T true := by
  let : TopologicalSpace (SpaceOf P) := RealizationTopology P
  let : TopologicalSpace (SpaceOf T) := RealizationTopology T
  obtain ⟨j,hj,⟨g,⟨H⟩,⟨K⟩⟩,_⟩ := h
  refine ⟨j,hj,⟨g,⟨H⟩,⟨K⟩⟩,fun _ => ⟨?_,fun y => ⟨g y,⟨K.evalAt y⟩⟩⟩⟩
  intro x y hxy
  exact (Joined.symm ⟨H.evalAt x⟩).trans ((hxy.map g.continuous).trans ⟨H.evalAt y⟩)

#print axioms OMA.partial_1
#print axioms OMA.partial_2
