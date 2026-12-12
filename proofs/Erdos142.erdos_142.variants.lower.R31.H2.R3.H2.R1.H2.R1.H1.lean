import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R31.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R31.H2.R3.H2.R1.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter Real
open scoped Topology
open Erdos142 Filter


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H2_R1.H1 := by
  intro k N hk
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)) hAP).elim
  rintro m ⟨S, hS, hf, rfl⟩
  let B (c : ℕ) := (Finset.Icc 1 N).filter fun x => c + x ∈ S
  have bound (c : ℕ) : (B c).card ≤ Erdos142.r k N := by
    apply le_csSup
    · refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro n ⟨U, hU, _, rfl⟩
      exact Finset.card_le_card hU
    refine ⟨B c, Finset.filter_subset _ _, ?_, rfl⟩
    rintro T hT ⟨a, d, hc, he⟩
    apply hf ((fun x => c + x) '' T)
    · rintro _ ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp (hT hx)).2
    refine ⟨c + a, d, ?_, ?_⟩
    · have inj : Function.Injective (fun x : ℕ => c + x) := fun _ _ h => Nat.add_left_cancel h
      exact (inj.encard_image T).trans hc
    · rw [he]
      ext y
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, add_assoc _ _ _⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨_, ⟨n, hn, rfl⟩, (add_assoc _ _ _).symm⟩
  have cover : S ⊆ B 0 ∪ (B N).image (fun x => N + x) := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hS hx)
    apply Finset.mem_union.mpr
    by_cases h : x ≤ N
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, h⟩, by simpa using hx⟩)
    · have e : N + (x - N) = x := by omega
      exact Or.inr (Finset.mem_image.mpr ⟨x - N, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (by omega), by rwa [e]⟩, e⟩)
  rw [two_mul]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (bound 0) (Finset.card_image_le.trans (bound N))))
