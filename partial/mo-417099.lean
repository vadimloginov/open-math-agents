import OMAStatements.S_mo_417099
import Mathlib
-- ID: mo-417099
-- UTC: 2026-12-26T14:13:33Z
-- SHA: c30125e2d7563ac4689ecc83b6f720e4b237cd59
-- Model: GPT-6
-- Necessary condition for stability. To refute existence it would suffice to
-- produce arbitrarily close admissible global perturbations with unbounded
-- pair distances or with pair distances approaching zero for each candidate.
open OMA.S_mo_417099

theorem OMA.partial_1 (h : type_of% @OMA.S_mo_417099.main) :
    ∃ q v : ℝ → Fin 3 → E, IsSolOn Set.univ q v ∧
      (∃ T : ℝ, 0 < T ∧ ∀ t, q (t + T) = q t ∧ v (t + T) = v t) ∧
      ∃ δ a b : ℝ, 0 < δ ∧ 0 < a ∧
        ∀ x w : ℝ → Fin 3 → E, IsSolOn (Set.Ici 0) x w →
          ∑ i, x 0 i = ∑ i, q 0 i →
          ∑ i, w 0 i = ∑ i, v 0 i →
          dist (x 0, w 0) (q 0, v 0) < δ →
          ∀ t : ℝ, 0 ≤ t → ∀ i j, i ≠ j →
            a < dist (x t i) (x t j) ∧ dist (x t i) (x t j) < b := by
  obtain ⟨q, v, sol, ⟨T, ht, per⟩, stable⟩ := h
  have cont (i : Fin 3) : Continuous (fun t => q t i) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hasDerivWithinAt_univ.mp ((sol t trivial).2 i).1).continuousAt
  let P := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  let d (p : P) (t : ℝ) := dist (q t p.val.1) (q t p.val.2)
  let D := ⋃ p : P, Set.range (d p)
  have compact : IsCompact D := by
    apply isCompact_iUnion
    intro p
    have period : Function.Periodic (d p) T := by
      intro t
      simp only [d, (per t).1]
    exact period.compact_of_continuous ht.ne' ((cont _).dist (cont _))
  have mem (s : ℝ) (i j : Fin 3) (hne : i ≠ j) : dist (q s i) (q s j) ∈ D :=
    Set.mem_iUnion.mpr ⟨⟨(i,j), hne⟩, s, rfl⟩
  have nonempty : D.Nonempty := ⟨_, mem 0 0 1 (by decide)⟩
  obtain ⟨m, hm, lower⟩ := compact.exists_isLeast nonempty
  obtain ⟨M, _, upper⟩ := compact.exists_isGreatest nonempty
  have pos : 0 < m := by
    obtain ⟨p, s, rfl⟩ := Set.mem_iUnion.mp hm
    exact dist_pos.mpr ((sol s trivial).1 _ _ p.property)
  have he : 0 < m / 4 := by linarith
  obtain ⟨δ, hd, near⟩ := stable _ he
  refine ⟨q, v, sol, ⟨T, ht, per⟩, δ, m / 2, M + m / 2, hd, by linarith, ?_⟩
  intro x w sx cx cw close t ht' i j hij
  obtain ⟨R, s, hs⟩ := near x w sx cx cw close t ht'
  rw [Prod.dist_eq, max_lt_iff] at hs
  have hpos : ∀ k, dist (R (x t k)) (q s k) < m / 4 :=
    (dist_pi_lt_iff he).mp hs.1
  have diff := dist_dist_dist_le (R (x t i)) (R (x t j)) (q s i) (q s j)
  rw [Real.dist_eq, R.dist_map] at diff
  obtain ⟨l,u⟩ := abs_le.mp diff
  have lo : m ≤ dist (q s i) (q s j) := lower (mem s i j hij)
  have hi : dist (q s i) (q s j) ≤ M := upper (mem s i j hij)
  constructor <;> linarith [hpos i, hpos j]
