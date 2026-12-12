import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R12.H2.R3.H1.R3.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R12.H2.R3.H1.R3.H1.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter Real
open scoped Topology
open Erdos142 Filter Real
open Erdos142 Real
open Erdos142


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2.H1 := by
  intro k N
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro m ⟨A, hA, hf, rfl⟩
  let B (c : ℕ) := (Finset.Icc 1 N).filter (fun x => c + x ∈ A)
  have bound (c : ℕ) : (B c).card ≤ Erdos142.r k N := by
    apply le_csSup
    · refine ⟨N, ?_⟩
      rintro n ⟨S, hS, _, rfl⟩
      exact (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
    refine ⟨B c, Finset.filter_subset _ _, ?_, rfl⟩
    rintro t ht ⟨a, d, hc, he⟩
    apply hf ((fun x => c + x) '' t)
    · rintro _ ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp (ht hx)).2
    refine ⟨c + a, d, ?_, ?_⟩
    · exact (ENat.card_congr (Equiv.Set.imageOfInjOn _ t
        (show Function.Injective (fun x : ℕ => c + x) from fun _ _ h => Nat.add_left_cancel h).injOn).symm).trans hc
    · rw [he]
      ext y
      simp [add_assoc]
  have cover : A ⊆ B 0 ∪ (B N).image (fun x => N + x) := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hA hx)
    apply Finset.mem_union.mpr
    by_cases h : x ≤ N
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, h⟩, by simpa using hx⟩)
    · have eq : N + (x - N) = x := by omega
      exact Or.inr (Finset.mem_image.mpr ⟨x - N, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (by omega), eq.symm ▸ hx⟩, eq⟩)
  rw [two_mul]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (bound 0) (Finset.card_image_le.trans (bound N))))
