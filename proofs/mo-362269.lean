import OMAStatements.S_mo_362269
import Mathlib

-- Problem: mo-362269
-- Upstream: https://mathoverflow.net/questions/362269
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_362269
open OMA.S_mo_362269

variable {S : A1Site} {G : GroupData} (E : EtaleCohomologyTheory S G) (i : Nat)

theorem sections (X : S.Obj) : E.map i (S.i0 X) = E.map i (S.i1 X) := by
  obtain ⟨e, he⟩ := E.proj_iso i X
  have h := (E.map_comp i (S.proj X) (S.i0 X)).symm.trans
    ((congrArg (E.map i) ((S.proj_i0 X).trans (S.proj_i1 X).symm)).trans
      (E.map_comp i (S.proj X) (S.i1 X)))
  rw [← he] at h
  have hf : (E.map i (S.i0 X)).toFun = (E.map i (S.i1 X)).toFun := by
    funext w
    have hw := congrArg (fun m => m.toFun (e.invHom.toFun w)) h
    simpa only [GaloisHom.comp, e.right_inv] using hw
  exact by
    generalize E.map i (S.i0 X) = a, E.map i (S.i1 X) = b at hf ⊢
    cases a
    cases b
    congr

variable {X Y : S.Obj} {f g : S.Hom X Y}

theorem elementary (h : A1Homotopic S f g) : E.map i f = E.map i g := by
  obtain ⟨H, rfl, rfl⟩ := h
  rw [E.map_comp, E.map_comp, sections E i]

theorem chain (h : A1HomotopyRel S f g) : E.map i f = E.map i g := by
  induction h with
  | refl => rfl
  | step h => exact elementary E i h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end OMA.Aux_mo_362269

open OMA.Aux_mo_362269 in
theorem OMA.solution : type_of% @OMA.S_mo_362269.main := by
  refine ⟨fun _ _ E i X => sections E i X, fun _ _ E i _ _ _ _ => elementary E i,
    fun _ _ E i _ _ _ _ => chain E i, ?_⟩
  intro S G E i X Y e
  have hl := chain E i e.left_hom
  have hr := chain E i e.right_hom
  rw [E.map_comp, E.map_id] at hl hr
  refine ⟨⟨E.map i e.toMor, E.map i e.invMor, ?_, ?_⟩, rfl, rfl⟩
  · intro v
    exact congrArg (fun m => m.toFun v) hr
  · intro w
    exact congrArg (fun m => m.toFun w) hl
