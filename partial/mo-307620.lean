import OMAStatements.S_mo_307620
import Mathlib
-- ID: mo-307620
-- UTC: 2026-12-23T15:55:22Z
-- SHA: f08375248bc516d48ac65ab0622820cb107592b1
-- Model: GPT-6
-- It remains to bound the shortfall of the logarithmic rank uniformly
-- over the composita L = F K_n. This reduction applies to every finite layer.
open NumberField NumberField.InfinitePlace OMA.S_mo_307620

theorem OMA.partial_1 (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (C : ℕ) :
    leopoldtDefect p L ≤ C ↔ Module.finrank K L ≤ padicUnitRank p L + C + 1 := by
  letI : IsTotallyComplex L := isTotallyComplex_of_algebra K L
  have hd := Module.finrank_mul_finrank ℚ K L
  rw [hK, IsTotallyComplex.finrank L] at hd
  rw [leopoldtDefect, NumberField.Units.finrank_eq, NumberField.Units.rank,
    card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
  omega

#print axioms OMA.partial_1
