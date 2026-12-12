import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R3.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter Real
open scoped Topology
open Erdos142 Filter Real
open scoped BigOperators
open Erdos142 Real
open Erdos142


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1.H2 := by
  intro k l N hk hkl
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    exact Finset.card_le_card hA
  · refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have he : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    subst A
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)) hAP).elim
  rintro _ ⟨A, hA, hf, rfl⟩
  refine ⟨A, hA, ?_, rfl⟩
  rintro B hB ⟨a, d, hc, he⟩
  have hd : d ≠ 0 := by
    rintro rfl
    have hb : B = {a} := by
      rw [he]
      ext x
      constructor
      · rintro ⟨i, _, rfl⟩
        simp
      · rintro (rfl : x = a)
        exact ⟨0, by exact_mod_cast (show 0 < l by omega), by simp⟩
    rw [hb] at hc
    have heq : (1 : ℕ∞) = l := by simpa using hc
    have heqNat : 1 = l := by exact_mod_cast heq
    omega
  let f := fun n : ℕ ↦ a + n • d
  have hi : Function.Injective f := by
    intro i j hij
    simp only [f, smul_eq_mul, add_right_inj] at hij
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) hij
  let C := (Finset.range k).image f
  have hC : (C : Set ℕ) ⊆ B := by
    rw [he]
    intro x hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, by exact_mod_cast (Finset.mem_range.mp hi').trans_le hkl, rfl⟩
  have hap : (C : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · simp [C, Finset.card_image_of_injective _ hi]
    · ext x
      simp [C, f]
  have h := hf _ (hC.trans hB) hap
  exact False.elim ((show (1 : ℕ∞) < k by exact_mod_cast (show 1 < k by omega)).not_ge h)
