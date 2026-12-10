import OMAStatements.S_mo_368079
import Mathlib

-- Problem: mo-368079
-- Upstream: https://mathoverflow.net/questions/368079
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_368079
open OMA.S_mo_368079

def sch : SchemeCat.{0} where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun f g => xor f g
  id_comp := by intro _ _ f; cases f <;> rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  assoc := by intro _ _ _ _ h g f; cases h <;> cases g <;> cases f <;> rfl
  IsSmooth := fun _ => True
  IsEtale := fun _ => True
  IsSurj := fun _ => True

def ctx : EtaleStackContext where
  Sch := sch
  X := ()
  StackVal := fun _ => Bool
  Eqv := fun x y => x = y
  eqv_refl := fun _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h1 h2 => h1.trans h2
  pull := fun {_ _} (f : Bool) (x : Bool) => xor x f
  pull_comp := by
    intro _ _ _ f g x
    change xor (xor (x : Bool) (f : Bool)) (g : Bool) = xor (x : Bool) (xor (f : Bool) (g : Bool))
    cases (x : Bool) <;> cases (f : Bool) <;> cases (g : Bool) <;> rfl
  pull_eqv := by
    intro _ _ f x y h
    cases h
    rfl
  P := fun _ (u : Bool) => u
  P_nat := by
    intro _ _ f u
    rfl
  rep_smooth_surj := by
    intro U x
    refine ⟨(), (false : Bool), (x : Bool), trivial, trivial, ?_⟩
    cases (x : Bool) <;> rfl
  smooth_surj_etale_section := by
    intro _ _ p _ _
    refine ⟨(), p, (false : Bool), trivial, trivial, ?_⟩
    change xor (p : Bool) false = p
    cases (p : Bool) <;> rfl

end OMA.Aux_mo_368079

theorem OMA.solution : type_of% @OMA.S_mo_368079.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C U x
    obtain ⟨W, p1, p2, hs, hsurj, he⟩ := C.rep_smooth_surj U x
    obtain ⟨U', g, s, het, hsurj', hcomp⟩ := C.smooth_surj_etale_section p1 hs hsurj
    refine ⟨U', g, C.Sch.comp p2 s, het, hsurj', ?_⟩
    have h1 := C.P_nat s p2
    have h2 := C.pull_eqv s he
    have h3 := C.pull_comp p1 s x
    rw [hcomp] at h3
    exact C.eqv_trans (C.eqv_symm h1) (C.eqv_trans h2 h3)
  · intro Sch D
    refine ⟨D.etale_base_change D.h_etale D.pb_comm, ?_⟩
    rw [← D.factor, Sch.assoc, D.pb_comm, ← Sch.assoc, D.sigma_sec, Sch.id_comp]
  · refine ⟨OMA.Aux_mo_368079.ctx, (), (true : Bool), (false : Bool), ?_, (), (false : Bool), (true : Bool), trivial, trivial, ?_⟩
    · intro h
      exact Bool.noConfusion h
    · rfl
