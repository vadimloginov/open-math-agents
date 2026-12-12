import OMAReductions.R_oeis_a055173_R1
import Mathlib

-- Step oeis-a055173.R1.H1: hypothesis H1 of reduction oeis-a055173.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a055173


namespace OMA.AuxStep

open OMA.S_oeis_a055173

lemma positive (n x : ℕ) (hx : x ∈ stage n) : 1 ≤ x := by
  induction n generalizing x with
  | zero => simp [stage] at hx; exact hx.ge
  | succ n ih =>
    rw [stage, List.mem_append] at hx
    rcases hx with h | h
    · exact ih x h
    obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp h
    have mem := List.mem_eraseDups.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ih _ mem
    · exact List.count_pos_iff.mpr mem

lemma persist {i n x : ℕ} (h : i ≤ n) (hx : x ∈ stage i) : x ∈ stage n := by
  induction h with
  | refl => exact hx
  | step _ ih => rw [stage]; exact List.mem_append_left _ ih

def ones (i : ℕ) := (stage i).count 1

lemma pair_mem (i : ℕ) (x : ℕ) (hx : x ∈ [1, ones i]) :
    x ∈ nextSegment (stage i) := by
  exact List.mem_flatMap.mpr ⟨1, List.mem_eraseDups.mpr
    (persist (Nat.zero_le i) (by simp [stage])), hx⟩

lemma growth : StrictMono ones := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold ones
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr (pair_mem i 1 (by simp)))

lemma enough (n : ℕ) : n ≤ (stage n).eraseDups.length := by
  have sub : (Finset.range n).image ones ⊆ (stage n).eraseDups.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    apply List.mem_toFinset.mpr
    apply List.mem_eraseDups.mpr
    apply persist (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [stage]
    exact List.mem_append_right _ (pair_mem i _ (by simp))
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ growth.injective, Finset.card_range] at h
  exact h.trans (List.toFinset_card_le _)

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a055173_R1.H1 := by
  unfold OMA.R_oeis_a055173_R1.H1
  intro n hn
  change 1 ≤ n at hn
  let s := {k : ℕ | n - 1 < (OMA.S_oeis_a055173.stage k).eraseDups.length}
  have hs : s.Nonempty := ⟨n, lt_of_lt_of_le (by omega) (OMA.AuxStep.enough n)⟩
  have h : n - 1 < (OMA.S_oeis_a055173.stage (sInf s)).eraseDups.length :=
    Nat.sInf_mem hs
  change 1 ≤ (OMA.S_oeis_a055173.stage (sInf s)).eraseDups.getD (n - 1) 0
  rw [List.getD_eq_getElem _ _ h]
  exact OMA.AuxStep.positive _ _ (List.mem_eraseDups.mp (List.getElem_mem h))
