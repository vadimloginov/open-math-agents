import OMAStatements.S_mo_381456
import Mathlib

-- Problem: mo-381456
-- Upstream: https://mathoverflow.net/questions/381456
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_381456
open Finset

lemma count_bound (n T : ℕ) (hT : 2 ≤ T) :
    (((Finset.range n).filter Nat.Prime).card : ℝ) * Real.log T ≤
      T * Real.log T + Real.log 4 * n := by
  set S := (Finset.range n).filter Nat.Prime
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun p => p < T)
  have h1 : (S.filter (fun p => p < T)).card ≤ T := by
    calc (S.filter (fun p => p < T)).card ≤ (Finset.range T).card :=
          Finset.card_le_card (fun p hp => by simp only [Finset.mem_filter] at hp; simpa using hp.2)
      _ = T := Finset.card_range T
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  have h2 : ((S.filter (fun p => ¬ p < T)).card : ℝ) * Real.log T ≤ Real.log 4 * n := by
    calc ((S.filter (fun p => ¬ p < T)).card : ℝ) * Real.log T
        = ∑ p ∈ S.filter (fun p => ¬ p < T), Real.log T := by rw [Finset.sum_const]; simp
      _ ≤ ∑ p ∈ S.filter (fun p => ¬ p < T), Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter, not_lt] at hp
          exact Real.log_le_log (by positivity) (by exact_mod_cast hp.2)
      _ ≤ ∑ p ∈ Nat.primesLE n, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [S, Finset.mem_filter, Finset.mem_range] at hp
            rw [Nat.mem_primesLE]; exact ⟨hp.1.1.le, hp.1.2⟩
          · intro p _ _; exact Real.log_natCast_nonneg p
      _ = Chebyshev.theta n := (Chebyshev.theta_eq_sum_primesLE_log n).symm
      _ ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (by positivity)
  have h1' : ((S.filter (fun p => p < T)).card : ℝ) ≤ T := by exact_mod_cast h1
  have hsplit' : (S.card : ℝ) = (S.filter (fun p => p < T)).card +
      (S.filter (fun p => ¬ p < T)).card := by exact_mod_cast hsplit.symm
  rw [hsplit', add_mul]
  nlinarith

end OMA.Aux_mo_381456

theorem OMA.solution : type_of% @OMA.S_mo_381456.main := by
  intro ε hε
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set x0 := Real.exp (4 * Real.log 4 / ε)
  set T : ℕ := ⌈x0⌉₊ + 2
  have hT2 : 2 ≤ T := by omega
  have hx0T : x0 ≤ T := by
    have := Nat.le_ceil x0
    simp only [T]; push_cast; linarith
  have hlogT : 4 * Real.log 4 / ε ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos _) hx0T
    rwa [Real.log_exp] at this
  have hlogTpos : 0 < Real.log T := lt_of_lt_of_le (by positivity) hlogT
  have hq : Real.log 4 / Real.log T ≤ ε / 4 := by
    rw [div_le_iff₀ hlogTpos]
    have := mul_le_mul_of_nonneg_left hlogT hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this
    linarith
  refine ⟨⌈2 * T / ε⌉₊ + 1, fun n hn => ?_⟩
  have hn' : 2 * (T : ℝ) / ε < n := by
    have := Nat.le_ceil (2 * (T : ℝ) / ε)
    have : ((⌈2 * (T : ℝ) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn'
  have hTn : (T : ℝ) / n < ε / 2 := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hε] at hn'
    linarith
  have hb := OMA.Aux_mo_381456.count_bound n T hT2
  rw [div_lt_iff₀ hnpos]
  rw [div_lt_iff₀ hnpos] at hTn
  rw [div_le_iff₀ hlogTpos] at hq
  set c := (((Finset.range n).filter Nat.Prime).card : ℝ)
  -- c * logT ≤ T logT + log4 n ; log4 ≤ ε/4 logT ; T < ε/2 n
  have : c * Real.log T < ε * n * Real.log T := by nlinarith
  exact lt_of_mul_lt_mul_right this hlogTpos.le
