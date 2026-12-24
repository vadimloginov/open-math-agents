import OMAStatements.S_binary_skew_symmetric_broadcast_channel_capacity
-- ID: binary-skew-symmetric-broadcast-channel-capacity
-- UTC: 2026-12-24T10:41:48Z
-- SHA: 5130007c9c0effa045ac1ae07fc046eb2bebecc9
-- Model: GPT-6

open OMA.S_binary_skew_symmetric_broadcast_channel_capacity
-- Finite block converse for any joint decoder, hence also for two private decoders.
-- This upper bound on total success still leaves a gap to Marton's region.
theorem OMA.partial_1 {M : Type} [Fintype M] [DecidableEq M] {n : ℕ}
    (enc : M → Fin n → Fin 2) (dec : (Fin n → Fin 2 × Fin 2) → M) :
    (∑ m, ∑ y : Fin n → Fin 2 × Fin 2,
      if dec y = m then ∏ i, bssc (enc m i) (y i) else 0) ≤ (3 / 2 : ℝ)^n := by
  let w : Fin 2 × Fin 2 → ℝ := fun y => if y = (1,0) then 0 else 1/2
  have hw (x : Fin 2) (y : Fin 2 × Fin 2) : 0 ≤ bssc x y ∧ bssc x y ≤ w y := by
    obtain ⟨a,b⟩ := y
    fin_cases x <;> fin_cases a <;> fin_cases b <;> norm_num [bssc, w, Fin.ext_iff]
  have hs : ∑ y, w y = 3/2 := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, w]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y : Fin n → Fin 2 × Fin 2, ∏ i, w (y i) := by
      apply Finset.sum_le_sum
      intro y _
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact Finset.prod_le_prod (fun i _ => (hw _ _).1) (fun i _ => (hw _ _).2)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) => w)]
      simp [hs, div_pow]
