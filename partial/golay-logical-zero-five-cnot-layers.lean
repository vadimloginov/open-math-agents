import OMAStatements.S_golay_logical_zero_five_cnot_layers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
-- ID: golay-logical-zero-five-cnot-layers
-- UTC: 2026-12-23T20:46:56Z
-- SHA: a28354958169e75180735e62dce7f908185f5766
-- Upstream: bc46b6791e94849c20bc52899afc7cbf123a571f
-- Model: GPT-6

open OMA.S_golay_logical_zero_five_cnot_layers

-- The first lemma prepares the normalized uniform input for the CNOT
-- network, with the Hadamard positions chosen for the pairs in Ganesan,
-- arXiv:2610.35579, Appendix A.4. The second reduces parity to Boolean XOR.
-- A disjoint five-layer network realizing the dual constraints is missing.

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
theorem OMA.partial_1 :
    let A (s : Finset Wire) (a : ℂ) : State :=
      fun x => if ∀ i ∈ s, x i = false then a else 0
    (∀ (i : Wire) (s : Finset Wire) (a : ℂ) (_ : i ∉ s),
      applyLocal (A (insert i s) a) (.hadamard i) = A s (a / (Real.sqrt 2 : ℂ))) ∧
    List.foldl applyLocal initial [.hadamard 1, .hadamard 2, .hadamard 4, .hadamard 5, .hadamard 6, .hadamard 11, .hadamard 14, .hadamard 15, .hadamard 20, .hadamard 21, .hadamard 22] = A (insert 0 (insert 3 (insert 7 (insert 8 (insert 9 (insert 10 (insert 12 (insert 13 (insert 16 (insert 17 (insert 18 (insert 19 (∅))))))))))))) (((Real.sqrt (2 ^ 11) : ℝ) : ℂ)⁻¹) := by
  classical
  let A (s : Finset Wire) (a : ℂ) : State :=
    fun x => if ∀ i ∈ s, x i = false then a else 0
  have init : initial = A Finset.univ 1 := by
    funext x
    simp [initial, A, funext_iff]
  have step (i : Wire) (s : Finset Wire) (a : ℂ) (hi : i ∉ s) :
      applyLocal (A (insert i s) a) (.hadamard i) = A s (a / (Real.sqrt 2 : ℂ)) := by
    funext x
    have hu (b : Bool) : (∀ j ∈ s, Function.update x i b j = false) ↔ ∀ j ∈ s, x j = false := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp [A, applyLocal, hu, ite_div]
  have norm : ((Real.sqrt (2 ^ 11) : ℝ) : ℂ)⁻¹ = (1:ℂ) / (Real.sqrt 2 : ℂ)^11 := by
    have h : Real.sqrt (2 ^ 11) = (Real.sqrt 2)^11 := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) 11), ← pow_mul, mul_comm 11 2, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [h, Complex.ofReal_pow, one_div]

  have hH : List.foldl applyLocal initial [.hadamard 1, .hadamard 2, .hadamard 4, .hadamard 5, .hadamard 6, .hadamard 11, .hadamard 14, .hadamard 15, .hadamard 20, .hadamard 21, .hadamard 22] = A (insert 0 (insert 3 (insert 7 (insert 8 (insert 9 (insert 10 (insert 12 (insert 13 (insert 16 (insert 17 (insert 18 (insert 19 (∅))))))))))))) ((1 : ℂ) / (Real.sqrt 2 : ℂ)^11) := by
    rw [init, show (Finset.univ : Finset Wire) = insert 1 (insert 2 (insert 4 (insert 5 (insert 6 (insert 11 (insert 14 (insert 15 (insert 20 (insert 21 (insert 22 (insert 0 (insert 3 (insert 7 (insert 8 (insert 9 (insert 10 (insert 12 (insert 13 (insert 16 (insert 17 (insert 18 (insert 19 (∅))))))))))))))))))))))) by decide +kernel]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    rw [List.foldl_cons, step _ _ _ (by simp)]
    simp only [List.foldl_nil, div_div]
    norm_num [pow_succ, mul_assoc]
  rw [← norm] at hH
  exact ⟨step, hH⟩

theorem OMA.partial_2 :
    let P (x : Bits) (s : Finset Wire) := decide ((s.filter (fun k => x k = true)).card % 2 = 1)
    (∀ (x : Bits) (i : Wire) (s : Finset Wire) (_ : i ∉ s),
      P x (insert i s) = xor (x i) (P x s)) ∧
    (∀ (x : Bits) (s : Finset Wire),
      ((s.filter (fun k => x k = true)).card % 2 = 0) ↔ P x s = false) := by
  let P (x : Bits) (s : Finset Wire) := decide ((s.filter (fun k => x k = true)).card % 2 = 1)
  have ins (x : Bits) (i : Wire) (s : Finset Wire) (hi : i ∉ s) :
      P x (insert i s) = xor (x i) (P x s) := by
    have hn : i ∉ s.filter (fun k => x k = true) := fun h => hi (Finset.mem_filter.mp h).1
    unfold P
    rw [Finset.filter_insert]
    cases he : x i
    · simp
    · simp only [if_true, Finset.card_insert_of_notMem hn, Bool.true_xor]
      rw [Bool.eq_iff_iff]
      simp
      omega
  have ev (x : Bits) (s : Finset Wire) :
      ((s.filter (fun k => x k = true)).card % 2 = 0) ↔ P x s = false := by
    simp only [P, decide_eq_false_iff_not]
    omega
  exact ⟨ins, ev⟩
