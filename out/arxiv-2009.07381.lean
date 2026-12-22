import OMAStatements.S_arxiv_2009_07381
import Mathlib

-- ID: arxiv-2009.07381
-- UTC: 2026-12-22T18:28:44Z
-- SHA: e4b90cd2d76cf4cb615611e61e40ef1c6b35eef5
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07381.main := by
  intro k _ _ n d r _ M _ L hL a ha
  let points : Fin d ↪ (Fin n → k) :=
    ⟨fun l j => a (L l j), by
      intro l t h
      exact L.injective (funext fun j => ha (congrFun h j))⟩
  refine ⟨points, fun _ _ => rfl, ?_⟩
  intro l i
  obtain ⟨j, hj⟩ := (hL (L l)).mp ⟨l, rfl⟩ i
  unfold OMA.S_arxiv_2009_07381.distractedGenerator
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (L l j), hj⟩)
  exact sub_self _
