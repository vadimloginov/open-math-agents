import OMAStatements.S_mo_323932
import Mathlib

-- ID: mo-323932
-- UTC: 2026-12-25T20:34:32Z
-- SHA: 9209b51b999a138ee082a18eba170516d1757a1e
-- Model: GPT-6
-- A witness requires a perfect matching of coordinate directions with nonzero
-- normalized curvature at a single point. This does not construct such a
-- manifold or bound its total Todd integral by its Betti numbers.

open OMA.S_mo_323932 MeasureTheory Finset

theorem OMA.partial_1 {n r : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (A : Atlas n X) (P : X → Mat r) (μ : Measure X)
    (h : (∑ i ∈ range (2*n+1), (betti X i : ℝ)) < ‖∫ x, density A P x ∂μ‖) :
    ∃ x : X, ∃ σ : Equiv.Perm (Fin (2*n)), ∀ i : Fin n,
      normalizedCurvature A P x (Pi.single (σ (firstIndex i)) 1)
        (Pi.single (σ (secondIndex i)) 1) ≠ 0 := by
  classical
  by_contra! bad
  have hz : ∀ x, density A P x = 0 := by
    intro x
    unfold density
    dsimp only
    refine (congrArg (· / _) ?_).trans (zero_div _)
    apply sum_eq_zero
    intro σ _
    refine (congrArg (_ * ·) ?_).trans (mul_zero _)
    obtain ⟨i, hi⟩ := bad x σ
    have hu : (univ : Finset (Finset (Fin n))) =
        (insert i (univ.erase i)).powerset := by simp
    rw [hu, sum_powerset_insert (notMem_erase i univ), ← sum_add_distrib]
    apply sum_eq_zero
    intro s hs
    have sub := mem_powerset.mp hs
    have ni := notMem_mono sub (notMem_erase i univ)
    have hc := card_le_card sub
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hc
    have li := i.isLt
    rw [card_insert_of_notMem ni, sum_insert ni, hi, zero_add,
      show n - s.card = n - (s.card + 1) + 1 by omega, pow_succ]
    ring
  simp_rw [hz] at h
  simp only [integral_zero, norm_zero] at h
  exact (not_lt_of_ge (by positivity)) h

