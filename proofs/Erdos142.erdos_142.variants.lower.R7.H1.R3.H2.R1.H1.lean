import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R7.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R7.H1.R3.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter Real
open scoped Topology
open Erdos142 Filter Asymptotics Real Finset
open Erdos142 Filter Finset


namespace OMA.AuxStep
open Finset Erdos142

lemma block {k : ℕ} {S : Finset ℕ} (hS : (S : Set ℕ).IsAPOfLengthFree k)
    (b c : ℕ) :
    ((Icc 1 b).filter fun x => c + x ∈ S).card ≤ r k b := by
  let T := (Icc 1 b).filter fun x => c + x ∈ S
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨(Icc 1 b).card, ?_⟩
    rintro n ⟨U, hU, _, rfl⟩
    exact card_le_card hU
  refine ⟨T, filter_subset _ _, ?_, rfl⟩
  rintro t ht ⟨a, d, hc, he⟩
  apply hS ((c + ·) '' t)
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_filter.mp (ht hx)).2
  refine ⟨c + a, d, ?_, ?_⟩
  · exact (ENat.card_congr (Equiv.Set.image (c + ·) t
      (fun _ _ h => Nat.add_left_cancel h)).symm).trans hc
  · rw [he]
    ext x
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, add_assoc _ _ _⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, ⟨n, hn, rfl⟩, (add_assoc _ _ _).symm⟩

lemma twice (k b : ℕ) : r k (b * 2) ≤ r k b * 2 := by
  apply csSup_le'
  rintro n ⟨S, hS, hf, rfl⟩
  let T := fun c : ℕ => (Icc 1 b).filter fun x => c + x ∈ S
  have sub : S ⊆ T 0 ∪ (T b).image (b + ·) := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hS hx)
    apply mem_union.mpr
    by_cases h : x ≤ b
    · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, h⟩, by simpa using hx⟩)
    · have he : b + (x - b) = x := by omega
      exact Or.inr (mem_image.mpr ⟨x - b, mem_filter.mpr
        ⟨mem_Icc.mpr (by omega), by rwa [he]⟩, he⟩)
  rw [mul_two]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (block hf b 0) (card_image_le.trans (block hf b b))))

end OMA.AuxStep

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1.H1 := by
  intro k _
  apply antitone_nat_of_succ_le
  intro n
  rw [pow_succ, pow_succ, div_le_div_iff₀ (by positivity) (by positivity),
    ← mul_assoc, mul_right_comm (↑(Erdos142.r k (2 ^ n)) : ℝ) (2 ^ n) 2]
  have h := OMA.AuxStep.twice k (2 ^ n)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast h
