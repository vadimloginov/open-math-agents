import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R31.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R31.H2.R3.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter Real
open scoped Topology
open Erdos142 Filter


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1.H1 := by
  intro k hk j
  rw [pow_succ, mul_two, two_mul]
  let N := 2 ^ j
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)) hAP).elim
  rintro m ⟨S, hS, hf, rfl⟩
  have bound (b : ℕ) (A : Finset ℕ) (ha : A ⊆ S)
      (hb : ∀ x ∈ A, b < x ∧ x ≤ b + N) : A.card ≤ Erdos142.r k N := by
    let B := A.image (fun x => x - b)
    have hc : B.card = A.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      change x - b = y - b at he
      have := hb x hx
      have := hb y hy
      omega
    rw [← hc]
    apply le_csSup
    · refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro n ⟨U, hu, -, rfl⟩
      exact Finset.card_le_card hu
    refine ⟨B, ?_, ?_, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have := hb x hx
      exact Finset.mem_Icc.mpr (by omega)
    rintro T ht ⟨a, d, hcard, he⟩
    apply hf ((fun x => b + x) '' T)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (ht hy)
      change b + (x - b) ∈ S
      rw [Nat.add_sub_of_le (hb x hx).1.le]
      exact ha hx
    refine ⟨b + a, d, ?_, ?_⟩
    · exact (ENat.card_congr (Equiv.Set.imageOfInjOn (fun x => b + x) T
        (fun _ _ _ _ h => Nat.add_left_cancel h)).symm).trans hcard
    · rw [he]
      ext y
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, add_assoc _ _ _⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨_, ⟨n, hn, rfl⟩, (add_assoc _ _ _).symm⟩
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ N)]
  apply add_le_add
  · apply bound 0 _ (Finset.filter_subset _ _)
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_Icc.mp (hS hx)).1, by simpa using h⟩
  · apply bound N _ (Finset.filter_subset _ _)
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
    exact ⟨lt_of_not_ge h, (Finset.mem_Icc.mp (hS hx)).2⟩
