import OMAStatements.S_mo_450169
import Mathlib
-- ID: mo-450169
-- UTC: 2026-12-22T23:17:23Z
-- SHA: 2ed695eab6caaee023c6775a15dd76085ccf0c81
-- Model: GPT-6

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_450169
open scoped Topology MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450169.main) := by
  intro h
  have tr : IsTransitionFamily (fun _ _ => Kernel.id) :=
    ⟨fun _ _ _ => inferInstance, fun _ => rfl, fun _ _ _ _ _ => Kernel.id_comp _⟩
  have gen : HasGenerator (fun _ _ => Kernel.id) (fun _ _ _ => 0) := by
    intro t ht f hf x
    simp [Kernel.id_apply, integral_dirac]
  have bad := h (Measure.dirac 0) (Filtration.const ℝ _ le_rfl)
    (fun _ _ => 1) (fun _ _ => Kernel.id) (fun _ => Kernel.id)
    (fun _ _ _ => 0) (fun _ _ => 0) 0 tr tr
    (fun _ => measurable_const) (Eventually.of_forall fun _ => continuous_const)
    (by
      intro s t hs hst f
      simp only [Kernel.id_apply, integral_dirac]
      exact Filter.EventuallyEq.of_eq (condExp_const (Filtration.const ℝ _ le_rfl |>.le s) (f 1)))
    gen gen (fun _ _ _ => tendsto_const_nhds)
    (by intro t ht; simp [Kernel.Invariant])
  obtain ⟨ω, hw⟩ := bad.exists
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hw : (1 : ℝ) = 0)
