import OMAStatements.S_mo_110141
import Mathlib

-- ID: mo-110141
-- UTC: 2026-12-23T02:33:45Z
-- SHA: 8c1eb3407dcea069519822a0aba49155a48d503d
-- Model: unknown
-- Upstream: c688b82f6e3177ec0c6b5d0e4cfde129d205a284

open OMA.S_mo_110141 EuclideanGeometry

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_110141.main := by
  constructor
  · let c : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0,0], !₂[1,1], !₂[-1,1], !₂[-1,-1], !₂[1,-1]]
    let r : Fin 5 → ℝ := fun i => if i = 0 then Real.sqrt 2 - 1 else 1
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have ht := Real.sqrt_nonneg 2
    have pos : ∀ i, 0 < r i := by
      intro i
      unfold r
      split <;> nlinarith
    have spec (i j : Fin 5) (h : i ≠ j) :
        (wheel.Adj i j ∧ dist (c i) (c j) ^ 2 = (r i + r j)^2) ∨
        (¬wheel.Adj i j ∧ (r i + r j)^2 < dist (c i) (c j)^2) := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> (try contradiction) <;>
        norm_num [c, r, wheel, SimpleGraph.fromRel, Real.dist_eq, sq_abs, hs] <;> decide
    refine ⟨c, r, ⟨pos, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · intro i j h
      rcases spec i j h with q | q <;> nlinarith [q.2, dist_nonneg (x := c i) (y := c j)]
    · intro i j
      by_cases h : i = j
      · subst j
        simp
      rcases spec i j h with q | q
      · refine ⟨fun _ => ⟨h, ?_⟩, fun _ => q.1⟩
        nlinarith [q.2, pos i, pos j, dist_nonneg (x := c i) (y := c j)]
      · refine ⟨fun a => (q.1 a).elim, fun ⟨_, e⟩ => False.elim ?_⟩
        exact (ne_of_lt q.2) (congrArg (· ^ 2) e.symm)
  · rintro ⟨c, r, ⟨pos, sep, adj⟩, h1, h2, h3, h4⟩
    let m := midpoint ℝ (c 1) (c 3)
    have med (i : Fin 5) (a : wheel.Adj i 1) (b : wheel.Adj i 3) :
        dist (c i) m ^ 2 + (dist (c 1) (c 3) / 2)^2 = (r i + 1)^2 := by
      have e := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq (c i) (c 1) (c 3)
      rw [((adj i 1).mp a).2, ((adj i 3).mp b).2, h1, h3] at e
      unfold m
      linarith
    have e0 := med 0 (by unfold wheel; rw [SimpleGraph.fromRel_adj]; decide) (by unfold wheel; rw [SimpleGraph.fromRel_adj]; decide)
    have e2 := med 2 (by unfold wheel; rw [SimpleGraph.fromRel_adj]; decide) (by unfold wheel; rw [SimpleGraph.fromRel_adj]; decide)
    have e4 := med 4 (by unfold wheel; rw [SimpleGraph.fromRel_adj]; decide) (by unfold wheel; rw [SimpleGraph.fromRel_adj]; decide)
    rw [h2] at e2
    rw [h4] at e4
    have s := sep 1 3 (by decide)
    rw [h1,h3] at s
    have u : dist (c 4) m ≤ 1/5 := by nlinarith
    have t := dist_triangle (c 0) (c 4) m
    rw [((adj 0 4).mp (by unfold wheel; rw [SimpleGraph.fromRel_adj]; decide)).2, h4] at t
    have v := pow_le_pow_left₀ (dist_nonneg (x := c 0) (y := m))
      (show dist (c 0) m ≤ r 0 + 21/100 by linarith) 2
    have small : r 0 ≤ 1/10 := by nlinarith [sq_nonneg (dist (c 4) m)]
    have w := dist_triangle (c 2) (c 0) m
    rw [dist_comm (c 2) (c 0), ((adj 0 2).mp (by unfold wheel; rw [SimpleGraph.fromRel_adj]; decide)).2, h2] at w
    have z := pow_le_pow_left₀ (dist_nonneg (x := c 2) (y := m))
      (show dist (c 2) m ≤ 3/2 by linarith) 2
    nlinarith [sq_nonneg (dist (c 4) m)]
