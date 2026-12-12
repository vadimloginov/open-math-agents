import OMAStatements.S_mo_233637
import Mathlib

-- Problem: mo-233637
-- Upstream: https://mathoverflow.net/questions/233637
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_233637

namespace OMA.Aux_mo_233637

theorem atZero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (h : OMA.S_mo_233637.IsAddHom f) : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [← h, zero_add, add_zero]

theorem middle {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C} (hf : OMA.S_mo_233637.IsAddHom f)
    (he : IsExactAt f g) (ha : IsSubsingletonGroup A) (hc : IsSubsingletonGroup C) :
    IsSubsingletonGroup B := by
  intro b
  obtain ⟨a, rfl⟩ := (he b).mp (hc _)
  rw [ha a, atZero hf]

end OMA.Aux_mo_233637

open OMA.Aux_mo_233637

theorem OMA.solution : type_of% @OMA.S_mo_233637.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H inst
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t d ht hd
      exact le_of_not_gt fun h => hd.2 (ht.1 d h)
    · intro a b ha hb
      exact le_antisymm (le_of_not_gt fun h => hb.2 (ha.1 b h))
        (le_of_not_gt fun h => ha.2 (hb.1 a h))
    · intro a b ha hb
      exact le_antisymm (le_of_not_gt fun h => ha.2 (hb.1 a h))
        (le_of_not_gt fun h => hb.2 (ha.1 b h))
    · intro t d ht hd
      constructor
      · rintro rfl i hi
        exact (lt_or_gt_of_ne hi).elim (ht.1 i) (hd.1 i)
      · exact fun h => Classical.byContradiction fun hn => ht.2 (h t hn)
  · intro H K instH instK iso
    have e (i : Nat) : IsSubsingletonGroup (H i) ↔ IsSubsingletonGroup (K i) := by
      obtain ⟨f, hf, inj, surj⟩ := iso i
      constructor
      · intro h y
        obtain ⟨x, rfl⟩ := surj y
        rw [h x, atZero hf]
      · exact fun h x => inj x 0 ((h _).trans (h _).symm)
    simp only [HasDepth, HasDim, e, iff_self, implies_true, and_self]
  · intro R instR H instH s hs
    have ideal (i : Nat) : IsIdeal (Annihilator (s i)) := by
      obtain ⟨_, mul, add, lin⟩ := hs i
      refine ⟨fun x => atZero (f := fun r => s i r x) (fun r t => add r t x), ?_, ?_⟩
      · intro r t hr ht x
        rw [add, hr x, ht x, zero_add]
      · intro r t ht x
        rw [mul, ht x, atZero (lin r)]
    have unit (i : Nat) : IsSubsingletonGroup (H i) ↔ Annihilator (s i) 1 :=
      ⟨fun h x => h _, fun h x => ((hs i).1 x).symm.trans (h x)⟩
    refine ⟨ideal, ?_, unit, ?_, ?_, ?_⟩
    · intro d
      exact ⟨fun i _ => (ideal i).1,
        fun r t hr ht i hi => (ideal i).2.1 r t (hr i hi) (ht i hi),
        fun r t ht i hi => (ideal i).2.2 r t (ht i hi)⟩
    · exact fun i => ⟨fun h r x => h _, fun h => (unit i).mpr (h 1)⟩
    · intro t d ht hd
      constructor
      · rintro rfl i hi
        exact (unit i).mp (ht.1 i hi)
      · intro h
        exact le_antisymm (le_of_not_gt fun l => hd.2 (ht.1 d l))
          (le_of_not_gt fun l => ht.2 ((unit t).mpr (h t l)))
    · intro t d m p ht _ maximal lower hp proper contains
      have sub (r : R) (hr : m r) : p r := contains r fun i hi => lower i hi r hr
      have rev := (maximal p hp sub).resolve_right proper
      refine ⟨?_, fun r => ⟨rev r, sub r⟩⟩
      exact lt_of_not_ge fun h => proper (contains 1 fun i hi =>
        (unit i).mp (ht.1 i (lt_of_lt_of_le hi h)))
  · intro A B C instA instB instC f g k les
    obtain ⟨hf, _, hk, inj, ex, _, nextEx⟩ := les
    refine ⟨?_, ?_, ?_⟩
    · exact fun _ a c i hi => middle (hf i) (ex i) (a i hi) (c i hi)
    · intro t b c i hi
      cases i with
      | zero => exact fun x => inj x 0 ((b 0 hi _).trans (b 0 hi _).symm)
      | succ j => exact middle (hk j) (nextEx j) (c j hi) (b _ hi)
    · exact fun _ a c i hi => middle (hf i) (ex i) (a i hi) (c i hi)
