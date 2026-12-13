import OMAStatements.S_mo_464544
import Mathlib

-- Problem: mo-464544
-- Upstream: https://mathoverflow.net/questions/464544
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_464544

open OMA.S_mo_464544

theorem separate {U : Type} (mem : U → U → Prop)
    (rep : Replacement mem) (empty : HasEmpty mem) : Separation mem := by
  classical
  intro a P
  by_cases h : ∃ z, mem z a ∧ P z
  · obtain ⟨z, hza, hz⟩ := h
    let f : U → U := fun x => if P x then x else z
    obtain ⟨b, hb⟩ := rep a (fun x y => y = f x)
      (fun x _ => ⟨f x, rfl, fun _ hy => hy⟩)
    refine ⟨b, fun y => (hb y).trans ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hp : P x
      · simpa only [f, if_pos hp] using And.intro hx hp
      · simpa only [f, if_neg hp] using And.intro hza hz
    · rintro ⟨hy, hp⟩
      exact ⟨y, hy, (if_pos hp).symm⟩
  · obtain ⟨e, he⟩ := empty
    exact ⟨e, fun x => iff_of_false (he x) (fun hx => h ⟨x, hx⟩)⟩

end OMA.Aux_mo_464544

theorem OMA.solution : type_of% @OMA.S_mo_464544.main := by
  refine ⟨?_, OMA.Aux_mo_464544.separate, ?_⟩
  · intro U mem coll sep a φ unique
    obtain ⟨c, hc⟩ := coll a φ (fun x hx => (unique x hx).exists)
    obtain ⟨b, hb⟩ := sep c (fun y => ∃ x, mem x a ∧ φ x y)
    refine ⟨b, fun y => (hb y).trans (and_iff_right_of_imp ?_)⟩
    rintro ⟨x, hx, hxy⟩
    obtain ⟨z, hz, hxz⟩ := hc x hx
    exact (unique x hx).unique hxz hxy ▸ hz
  · let mem : Bool → Bool → Prop := fun _ b => b = true
    have empty : OMA.S_mo_464544.HasEmpty mem := ⟨false, fun _ => Bool.false_ne_true⟩
    have failSep : ¬ OMA.S_mo_464544.Separation mem := by
      intro sep
      obtain ⟨b, hb⟩ := sep true (fun x => x = true)
      have h : mem true b := (hb true).mpr ⟨rfl, rfl⟩
      exact Bool.false_ne_true ((hb false).mp h).2
    refine ⟨Bool, mem, empty, ?_, failSep,
      fun rep => failSep (OMA.Aux_mo_464544.separate mem rep empty)⟩
    intro a φ total
    refine ⟨true, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := total x hx
    exact ⟨y, rfl, hy⟩
