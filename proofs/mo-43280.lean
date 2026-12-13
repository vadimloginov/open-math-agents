import OMAStatements.S_mo_43280
import Mathlib

-- Problem: mo-43280
-- Upstream: https://mathoverflow.net/questions/43280
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S M _ _ _ _ ρ ι _ s e hid horth hsum
    have hs : ∑ i ∈ s, ρ (e i) = 1 := by rw [← map_sum, hsum, map_one]
    refine ⟨?_, ?_, hs, ?_⟩
    · intro i hi
      rw [← map_mul, hid i hi]
    · intro i hi j hj hne
      rw [← map_mul, horth i hi j hj hne, map_zero]
    · intro m
      rw [← Finset.sum_smul, hs, one_smul]
  · intro H _ β B hB P same diff comm i v
    let x : ∀ k, H k := Function.update (fun k => (0 : H k)) i v
    have hx : x i = v := Function.update_self i v _
    rw [← hx, ← same i x, ← hB, comm, diff i (i + 1) (B x) (Nat.succ_ne_self i)]
  · intro R _ deg heven
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨k, hk⟩ := heven e
      omega
    · intro x hx
      norm_num [hx]
  · have hd : ∀ (a b : ℤ) (p : Polynomial ℤ),
        p.eval a = 1 → p.eval b = 0 → (a - b) ∣ 1 := by
      intro a b p ha hb
      simpa [ha, hb] using sub_dvd_eval_sub a b p
    refine ⟨hd, ?_, ?_⟩
    · rintro ⟨p, hp, hq⟩
      have h := hd 2 4 p hp hq
      norm_num at h
    · let f : Polynomial ℚ := C (1 / 3) * (X - 2) * (X - 4)
      let g : Polynomial ℚ := C (-1 / 2) * (X - 1) * (X - 4)
      refine ⟨f, g, 1 - (f + g), ?_, ?_⟩
      · ring
      · norm_num [f, g, eval_mul, eval_sub, eval_add]
