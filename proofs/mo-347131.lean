import OMAStatements.S_mo_347131
import Mathlib

-- Problem: mo-347131
-- Upstream: https://mathoverflow.net/questions/347131
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347131.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 1 one_ne_zero ENNReal.one_ne_top
  have he := hC (fun _ => 1) (by intros; simp)
  have hv : volume (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1)) = 1 := by
    simpa using (Real.volume_pi_Ioo (a := fun _ : Fin 3 => 0) (b := fun _ => 1))
  simp [eLpNorm_const' _ one_ne_zero ENNReal.one_ne_top, hv] at he
