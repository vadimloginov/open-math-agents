import OMAStatements.S_arxiv_2303_15610
import Mathlib
-- ID: arxiv-2303.15610
-- UTC: 2026-12-26T16:11:35Z
-- SHA: a8efc261352d085f88ae75cfa7f2a5b6ce4f385e
-- Model: GPT-6
-- Sorting gives a path for extreme endpoints under a projection condition.
-- General drawings need not have this projection. Closing the path may add crossings.
open OMA.S_arxiv_2303_15610

theorem OMA.partial_1 {n : ℕ} (hn : 2 ≤ n) (D : Drawing n) (a b : Fin n)
    (r : Plane → ℝ)
    (ha : ∀ i, i ≠ a → r (D.vertex a) < r (D.vertex i))
    (hb : ∀ i, i ≠ b → r (D.vertex i) < r (D.vertex b))
    (h : ∀ (e : Edge n) (i j : Fin n), e.val = s(i,j) →
      r (D.vertex i) ≤ r (D.vertex j) → ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo 0 1 →
      r (D.edge e t) ∈ Set.Ioo (r (D.vertex i)) (r (D.vertex j))) :
    ∃ p : Equiv.Perm (Fin n), p ⟨0, by omega⟩ = a ∧ p ⟨n - 1, by omega⟩ = b ∧
        CrossingFree D (PathEdges p) := by
  let p := Tuple.sort (r ∘ D.vertex)
  have m : Monotone (fun i => r (D.vertex (p i))) := Tuple.monotone_sort (r ∘ D.vertex)
  refine ⟨p, ?_, ?_, ?_⟩
  · by_contra he
    have H := m (show (⟨0, by omega⟩ : Fin n) ≤ p.symm a from Nat.zero_le _)
    exact (ha _ he).not_ge (by simpa only [Equiv.apply_symm_apply] using H)
  · by_contra he
    have H := m (show p.symm b ≤ (⟨n-1, by omega⟩ : Fin n) by change (p.symm b).val ≤ n-1; omega)
    exact (hb _ he).not_ge (by simpa only [Equiv.apply_symm_apply] using H)
  rintro e ⟨i, hi, ei⟩ f ⟨j, hj, fj⟩ nef t u ht hu eq
  have E := h e _ _ ei (m (by show i ≤ i+1; omega)) t ht
  have F := h f _ _ fj (m (by show j ≤ j+1; omega)) u hu
  rw [eq] at E
  rcases lt_trichotomy i j with hij|hij|hij
  · exact E.2.not_ge ((m (show (⟨i+1,hi⟩ : Fin n) ≤ ⟨j, by omega⟩ from hij)).trans F.1.le)
  · subst j
    exact nef (Subtype.ext (ei.trans fj.symm))
  · exact F.2.not_ge ((m (show (⟨j+1,hj⟩ : Fin n) ≤ ⟨i, by omega⟩ from hij)).trans E.1.le)
#print axioms OMA.partial_1
