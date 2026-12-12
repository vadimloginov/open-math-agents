import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R3.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R3.H1.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter Real
open scoped Topology
open Erdos142 Filter Real
open scoped BigOperators
open Erdos142 Real
open Erdos142


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R2.H2 := by
  intro k l N hk hkl
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨A, hA, hf, rfl⟩
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro n ⟨B, hB, _, rfl⟩
    exact (Finset.card_le_card hB).trans_eq (Nat.card_Icc _ _)
  refine ⟨A, hA, ?_, rfl⟩
  rintro t ht ⟨a, d, hc, rfl⟩
  have hd : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    have hl : 0 < (l : ℕ∞) := by exact_mod_cast (show 0 < l by omega)
    have he : {a + n • d | (n : ℕ) (_ : n < (l : ℕ∞))} = {a} := by
      ext x
      constructor
      · rintro ⟨n, _, rfl⟩
        simp [hz]
      · rintro rfl
        exact ⟨0, by simpa using hl, by simp⟩
    rw [he] at hc
    have heq : (1 : ℕ∞) = l := by simpa using hc
    have : 1 = l := by exact_mod_cast heq
    omega
  let f := fun n : ℕ ↦ a + n • d
  have hi : Function.Injective f := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  let B := (Finset.range k).image f
  have hb : (B : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    exact ht ⟨i, by exact_mod_cast (Finset.mem_range.mp hi').trans_le hkl, rfl⟩
  have hsmall := hf B hb ⟨a, d, by simp [B, Finset.card_image_of_injective _ hi], by
    ext x
    simp [B, f]⟩
  exact False.elim ((show 1 < (k : ℕ∞) by exact_mod_cast (show 1 < k by omega)).not_ge hsmall)
