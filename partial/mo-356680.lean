import OMAStatements.S_mo_356680
import Mathlib
-- ID: mo-356680
-- UTC: 2026-12-22T22:50:28Z
-- SHA: b4374534f3de17f5e3cef5f4728babddd9d0cff3
-- Model: GPT-6
-- In dimension one every change of charts is transverse.
-- In higher dimensions one still needs to construct a compatible atlas
-- from the Euler characteristic hypothesis. Dimension zero needs exclusion.

open OMA.S_mo_356680

theorem OMA.partial_1 (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin 1 → ℝ) M] : HasCodimOneFoliation 1 M := by
  letI : Unique (Fin (1 - 1) → ℝ) := ⟨⟨fun _ => 0⟩, fun _ => funext fun i => Fin.elim0 i⟩
  let h := Homeomorph.uniqueProd (Fin (1 - 1) → ℝ) ℝ
  refine ⟨by decide, Set.univ, ?_, ?_⟩
  · intro x
    refine ⟨(chartAt (Fin 1 → ℝ) x).trans
      ((Homeomorph.funUnique (Fin 1) ℝ).trans h.symm).toOpenPartialHomeomorph,
      Set.mem_univ _, mem_chart_source _ _, Set.mem_univ _⟩
  intro e _ f _ x hx
  let a := e.trans h.toOpenPartialHomeomorph
  let b := f.trans h.toOpenPartialHomeomorph
  refine ⟨e.source ∩ f.source, a.symm.trans b, e.open_source.inter f.open_source,
    hx, Set.Subset.rfl, ?_⟩
  intro y hy
  have ha : y ∈ a.source := ⟨hy.1, Set.mem_univ _⟩
  have hb : y ∈ b.source := ⟨hy.2, Set.mem_univ _⟩
  change a y ∈ (a.symm.trans b).source ∧ b y = b (a.symm (a y))
  exact ⟨⟨a.map_source ha, show a.symm (a y) ∈ b.source by rwa [a.left_inv ha]⟩,
    by rw [a.left_inv ha]⟩
