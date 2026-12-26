import OMAStatements.S_arxiv_2609_09972
import Mathlib
-- ID: arxiv-2609.09972
-- UTC: 2026-12-26T13:10:16Z
-- SHA: 1f0bff7dd78fd43ffae31247655e5cf9fbda2120
-- Model: GPT-6
open OMA.S_arxiv_2609_09972
open MeasureTheory
open scoped ENNReal NNReal
-- Percolation forces survival at the root, giving the weak comparison.
theorem OMA.partial_1 (d : ℕ) : survivalThreshold d ≤ percolationThreshold d := by
  apply sSup_le_sSup
  rintro x ⟨r, rfl, hr⟩
  refine ⟨r, rfl, measure_mono_null ?_ hr⟩
  intro w hw
  obtain ⟨p,hp,_,hs,_⟩ := hw 1
  simpa only [Set.mem_setOf_eq, hp] using hs 0

-- It remains to obtain a rate above the survival threshold with arbitrarily
-- small probabilities of long simple paths even for finite observation times.
theorem OMA.partial_2 (d : ℕ) (r : ℝ≥0)
    (hr : survivalThreshold d < (r : ℝ≥0∞))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n T : ℕ,
      clockLaw d {w | ∃ p : Fin (n+1) → Site d,
        p 0 = 0 ∧ Function.Injective p ∧
        (∀ i, ∃ x, Reaches w r (p i) x (T : ℝ)) ∧
        ∀ i j, i.val + 1 = j.val → Nearest (p i) (p j)} < ε) :
    survivalThreshold d < percolationThreshold d := by
  apply lt_of_lt_of_le hr
  apply le_sSup
  refine ⟨r, rfl, ?_⟩
  by_contra hn
  obtain ⟨n,T,ht⟩ := h _ (pos_of_ne_zero hn)
  apply (not_le_of_gt ht)
  apply measure_mono
  intro w hw
  obtain ⟨p,hp,hi,hs,he⟩ := hw n
  exact ⟨p,hp,hi,fun i => hs i T,he⟩
#print axioms OMA.partial_1
#print axioms OMA.partial_2
