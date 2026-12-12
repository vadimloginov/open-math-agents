import OMAStatements.S_mo_359309
import Mathlib

-- Problem: mo-359309
-- Upstream: https://mathoverflow.net/questions/359309
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Finset

theorem OMA.solution : type_of% @OMA.S_mo_359309.main := by
  intro F _ _ _ hodd s p
  have hc : ringChar F ≠ 2 := by
    intro he
    have := FiniteField.even_card_of_char_two he
    obtain ⟨k, hk⟩ := hodd
    omega
  have hz : (0 : F) ∈ s := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have count : (univ.erase (0 : F)).card = (s.erase 0).card * 2 := by
    have hm : Set.MapsTo (fun x : F => x ^ 2) ↑(univ.erase (0 : F)) ↑(s.erase 0) := by
      intro x hx
      exact mem_erase.mpr ⟨pow_ne_zero _ (mem_erase.mp hx).1,
        mem_image_of_mem _ (mem_univ x)⟩
    rw [card_eq_sum_card_fiberwise hm]
    calc
      _ = ∑ _y ∈ s.erase 0, 2 := by
        apply sum_congr rfl
        intro y hy
        obtain ⟨hne, hy'⟩ := mem_erase.mp hy
        obtain ⟨b, _, rfl⟩ := mem_image.mp hy'
        have hb : b ≠ 0 := by simpa using hne
        have hf : ((univ.erase (0 : F)).filter fun x => x ^ 2 = b ^ 2) = {b, -b} := by
          ext x
          simp only [mem_filter, mem_erase, mem_univ, and_true, sq_eq_sq_iff_eq_or_eq_neg,
            mem_insert, mem_singleton]
          exact and_iff_right_of_imp (by rintro (rfl | rfl) <;> simp [hb])
        rw [hf]
        exact card_pair (Ne.symm (mt (Ring.eq_self_iff_eq_zero_of_char_ne_two hc).mp hb))
      _ = _ := by simp
  rw [card_erase_of_mem (mem_univ _), card_univ] at count
  have hp : p = insert none (s.image some) := by
    ext x
    cases x with
    | none => exact iff_of_true (mem_image.mpr ⟨none, mem_univ _, rfl⟩) (mem_insert_self ..)
    | some a => simp [p, s, Option.exists]
  rw [hp, card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective F)]
  have := card_erase_add_one hz
  obtain ⟨k, hk⟩ := hodd
  omega
