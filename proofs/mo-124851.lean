import OMAStatements.S_mo_124851
import Mathlib

-- Problem: mo-124851
-- Upstream: https://mathoverflow.net/questions/124851
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124851.main) := by
  intro h
  let a : ℕ → ℝ := Nat.rec 2 (fun _ y => y ^ 2)
  have step (n : ℕ) : a (n + 1) = a n ^ 2 := rfl
  have bound (n : ℕ) : (n : ℝ) + 2 ≤ a n := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [step, Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨r, f, k, F, hr, hf⟩ := h (Polynomial.X ^ 2) a (by
    intro n
    simp [step])
  let x := r / 2
  have hx : 0 < x := by unfold x; positivity
  have hs := (hf x (by rw [abs_of_pos hx]; unfold x; linarith)).1
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
  have pos (n : ℕ) : 0 < a n := by
    linarith [bound n, Nat.cast_nonneg (α := ℝ) n]
  have low (n : ℕ) (hn : N ≤ n) : a N * x ^ N ≤ a n * x ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hax : 1 ≤ a n * x := (div_le_iff₀ hx).mp (by linarith [bound n])
      refine ih.trans ?_
      rw [step, pow_succ x n]
      nlinarith only [mul_le_mul_of_nonneg_left hax (mul_pos (pos n) (pow_pos hx n)).le]
  have lim := hs.summable.tendsto_atTop_zero
  obtain ⟨n, hn, hlt⟩ := ((Filter.eventually_ge_atTop N).and
    (lim.eventually (gt_mem_nhds (mul_pos (pos N) (pow_pos hx N))))).exists
  exact (low n hn).not_gt hlt
