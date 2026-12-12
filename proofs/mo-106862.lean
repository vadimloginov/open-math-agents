import OMAStatements.S_mo_106862
import Mathlib

-- Problem: mo-106862
-- Upstream: https://mathoverflow.net/questions/106862
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_106862 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106862.main) := by
  intro h
  let P : List (List (ℤ × ℕ × ℕ)) :=
    [[(1,1,0),(-2,0,0)], [(3,0,0),(-1,1,0)],
     [(1,0,1),(-2,0,0)], [(3,0,0),(-1,0,1)]]
  have hs : semialgSet P = Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (2 : ℝ) 3 := by
    ext ⟨x,y⟩
    norm_num [P, semialgSet, evalPoly2]
    constructor
    · rintro ⟨a,b,c,d⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a,b⟩,c,d⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hv : volume (semialgSet P) = 1 := by
    rw [hs, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have he : truncatedGridCover (semialgSet P) 1 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    simp only [truncatedGridCover, Set.mem_iUnion, Finset.mem_Ico] at hz
    obtain ⟨i, hi, j, _, ⟨w, hw, hc⟩, _⟩ := hz
    rw [hs] at hw
    have hu := hc.1.2
    have hl := hw.1.1
    norm_num at hi hu
    have hi' : (i : ℝ) < 1 := by exact_mod_cast hi.2
    linarith
  have hh := h P (by rw [hv]; simp) 1 le_rfl
  simp [he, hv] at hh
