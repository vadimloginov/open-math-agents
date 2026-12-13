import OMAStatements.S_mo_323413
import Mathlib

-- Problem: mo-323413
-- Upstream: https://mathoverflow.net/questions/323413
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_323413.main := by
  intro n m hn hm
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  let f : ZMod n → ZMod (n * m) := fun x => ↑(m * x.val)
  have hf (k : ℕ) : f ↑k = ↑(m * k) := by
    unfold f
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mul_comm n m,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  let i : ZMod n →+ ZMod (n * m) :=
    { toFun := f
      map_zero' := by simpa using hf 0
      map_add' := by
        intro x y
        obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
        obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective y
        rw [← Nat.cast_add, hf, hf, hf, Nat.mul_add, Nat.cast_add] }
  have hi (k : ℕ) : i ↑k = ↑(m * k) := hf k
  refine ⟨i, hi, ?_, ZMod.castHom_surjective _, ?_⟩
  · intro x y
    obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
    obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective y
    rw [hi, hi, ZMod.natCast_eq_natCast_iff', Nat.mul_comm n m,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ZMod.natCast_eq_natCast_iff']
    exact Nat.eq_of_mul_eq_mul_left hm
  · ext x
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
      rw [Set.mem_ofPred_eq, hi, map_natCast, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_right m k
    · obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
      rw [Set.mem_ofPred_eq, map_natCast, ZMod.natCast_eq_zero_iff]
      rintro ⟨a, rfl⟩
      exact ⟨↑a, hi a⟩
