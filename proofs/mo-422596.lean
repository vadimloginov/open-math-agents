import OMAStatements.S_mo_422596
import Mathlib

-- Problem: mo-422596
-- Upstream: https://mathoverflow.net/questions/422596
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_422596 Filter MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_422596.main := by
  let : TopologicalSpace (Fin 2) := ⊥
  let : MeasurableSpace (ℤ → Fin 2) := borel (ℤ → Fin 2)
  let : BorelSpace (ℤ → Fin 2) := ⟨rfl⟩
  let x : ℤ → Fin 2 := fun _ => 0
  have hx : shift x = x := rfl
  have hc : Continuous shift := continuous_pi fun k => continuous_apply (k + 1)
  have hm : Measurable shift := hc.measurable
  refine ⟨{x}, ⟨Set.singleton_nonempty _, isClosed_singleton, by simp [hx]⟩, ?_, ?_,
    Measure.dirac x, inferInstance, ?_, ⟨hm, ?_⟩, ?_⟩
  · intro Y hY hne _ _
    exact hne.subset_singleton_iff.mp hY
  · have hw (n : ℕ) : words {x} n = {fun _ => 0} := by
      ext w
      simp only [words, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
      simp [x, funext_iff, eq_comm]
    have hp (n : ℕ) : wordComplexity {x} n = 1 := by
      simp [wordComplexity, hw]
    simp [hp]
  · simp
  · rw [Measure.map_dirac x, hx]
  · intro A B _ _
    have hi (n : ℕ) : shift^[n] x = x := Function.iterate_fixed hx n
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [Measure.dirac_apply, Set.indicator, hi, ha, hb]
