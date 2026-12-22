import OMAStatements.S_oeis_a342559
import Mathlib

-- ID: oeis-a342559
-- UTC: 2026-12-22T17:25:33Z
-- SHA: 5586ff15e06a67d47ffb0708bd8011c170bf1011
-- Model: unknown
-- Optimal configurations exist. Sharp comparisons for the proposed records remain open.
open Set OMA.S_oeis_a342559

theorem OMA.partial_1 (n : ℕ) :
    IsGreatest {r ∈ Set.Icc (0 : ℝ) 1 |
      ∃ c : Fin n → EuclideanSpace ℝ (Fin 3),
        (∀ i, ‖c i‖ = 1) ∧ ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)}
      (packingRadius n) := by
  let V := EuclideanSpace ℝ (Fin 3)
  let C := {c : Fin n → V | ∀ i, ‖c i‖ = 1}
  have hc : IsCompact C := by
    have hh := isCompact_pi_infinite (X := fun _ : Fin n => V)
      (s := fun _ => Metric.sphere (0 : V) 1) (fun _ => isCompact_sphere _ _)
    simpa [C, Metric.mem_sphere] using hh
  let P := {p : ℝ × (Fin n → V) | ∀ i j, i ≠ j →
    2 * p.1 ≤ dist (p.2 i) (p.2 j)}
  have hp : IsClosed P := by
    simp only [P, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  let S := {r ∈ Icc (0 : ℝ) 1 | ∃ c ∈ C, (r,c) ∈ P}
  have hs : IsCompact S := by
    have he : S = Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ C) ∩ P) := by
      ext r
      constructor
      · rintro ⟨hr,c,hc',h⟩
        exact ⟨(r,c), ⟨⟨hr,hc'⟩,h⟩,rfl⟩
      · rintro ⟨⟨r,c⟩,⟨⟨hr,hc'⟩,h⟩,rfl⟩
        exact ⟨hr,c,hc',h⟩
    rw [he]
    exact ((isCompact_Icc.prod hc).inter_right hp).image continuous_fst
  have hn : S.Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
    · intro i
      change ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1
      rw [EuclideanSpace.norm_single, norm_one]
    · intro i j _
      rw [mul_zero]
      exact dist_nonneg
  exact ⟨hs.sSup_mem hn, fun _ hr => le_csSup hs.bddAbove hr⟩
