import OMAStatements.S_mo_309316
import Mathlib

-- Problem: mo-309316
-- Upstream: https://mathoverflow.net/questions/309316
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_309316

theorem OMA.solution : type_of% @OMA.S_mo_309316.main := by
  intro k m p s q Z hp hp1 hq hz hz2 μ
  have factor (f : Fin k → Fin m → Fin m → ℝ)
      (u : Fin k → ℝ) (v w : Fin m → ℝ)
      (h : ∀ i a b, f i a b = u i * v a * w b) :
      E p q f = (∑ i, p i * u i) * (∑ a, q a * v a) * (∑ b, q b * w b) := by
    unfold E
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum _ _ (p i * u i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h]
    ring
  have hn (i : Fin k) : 0 ≤ p i * (s i ^ 2 - μ) ^ 2 :=
    mul_nonneg (hp i) (sq_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, Finset.sum_nonneg (fun i _ => hn i), ?_⟩
  · rw [factor _ s Z (fun _ => 1) (by intros; ring), hz, mul_zero, zero_mul]
  · rw [factor _ (fun i => s i ^ 2) Z Z (by intros; ring), hz, mul_zero]
  · rw [factor _ (fun i => s i ^ 2) (fun a => Z a ^ 2) (fun _ => 1)
      (by intros; ring), hz2]
    simp only [mul_one, hq]
    rfl
  · rw [factor _ (fun i => s i ^ 2) (fun _ => 1) (fun b => Z b ^ 2)
      (by intros; ring), hz2]
    simp only [mul_one, hq]
    rfl
  · rw [factor _ (fun i => s i ^ 4) (fun a => Z a ^ 2) (fun b => Z b ^ 2)
      (by intros; ring), hz2, mul_one, mul_one]
    have expand (i : Fin k) : p i * (s i ^ 2 - μ) ^ 2 =
        p i * s i ^ 4 - p i * s i ^ 2 * (2 * μ) + p i * μ ^ 2 := by ring
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hp1]
    dsimp [μ]
    ring
  · rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
    constructor
    · intro h i hi
      have he := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
    · intro h i _
      rcases (hp i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul]
      · rw [h i hi, sub_self]
        ring
