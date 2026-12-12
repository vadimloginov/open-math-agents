import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R42.H2.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H2.R1.H2.R2.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter
open scoped Topology
open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R42
open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42
open Erdos142


open OMA.R_Erdos142_erdos_142_variants_lower_R42

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2_H1_R1.H2 := by
  intro k M N hk hM hMN
  have hk' : 1 < k := by omega
  have hpad : N ≤ (N / M + 1) * M := (Nat.lt_mul_div_succ N hM).le.trans_eq (mul_comm _ _)
  have hsize : M * (N / M + 1) ≤ 2 * N := by
    rw [mul_add, mul_one]
    have := Nat.mul_div_le N M
    omega
  calc
    _ ≤ M * ((N / M + 1) * Erdos142.r k M) :=
      Nat.mul_le_mul_left M ((r_mono hk' hpad).trans (r_mul_le hk' M _))
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hsize
