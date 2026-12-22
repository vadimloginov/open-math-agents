import OMAStatements.S_mo_491111
import Mathlib

-- Problem: mo-491111
-- Upstream: https://mathoverflow.net/questions/491111
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_491111.main := by
  intro _ _
  let s1 : Setoid Type :=
    { r := OMA.S_mo_491111.Equipotent
      iseqv :=
        { refl := fun X => ⟨Equiv.refl X⟩
          symm := fun ⟨e⟩ => ⟨e.symm⟩
          trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ } }
  let s2 : Setoid OMA.S_mo_491111.GroupTable :=
    { r := fun G H => Nonempty (OMA.S_mo_491111.TableIso G H)
      iseqv :=
        { refl := fun G => ⟨⟨Equiv.refl _, rfl, fun _ _ => rfl⟩⟩
          symm := fun ⟨e⟩ => ⟨⟨e.toEquiv.symm,
            e.toEquiv.symm_apply_eq.mpr e.map_one.symm,
            fun x y => by
              apply e.toEquiv.injective
              simp [e.map_mul]⟩⟩
          trans := fun ⟨e⟩ ⟨f⟩ => ⟨⟨e.toEquiv.trans f.toEquiv,
            by simp [e.map_one, f.map_one],
            fun x y => by simp [e.map_mul, f.map_mul]⟩⟩ } }
  have h1 : OMA.S_mo_491111.HasCardinalReps :=
    ⟨fun X => (Quotient.mk s1 X).out,
     fun X => s1.iseqv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk s1 X))),
     fun X Y h => by
       show (Quotient.mk s1 X).out = (Quotient.mk s1 Y).out
       rw [Quotient.sound (s := s1) h]⟩
  have h2 : OMA.S_mo_491111.HasSymGroupReps :=
    ⟨fun G => (Quotient.mk s2 G).out,
     fun G _ => s2.iseqv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk s2 G))),
     fun G H _ _ h => by
       show (Quotient.mk s2 G).out = (Quotient.mk s2 H).out
       rw [Quotient.sound (s := s2) h]⟩
  exact ⟨fun _ => h2, fun _ => h1⟩
