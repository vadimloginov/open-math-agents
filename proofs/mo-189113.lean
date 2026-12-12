import OMAStatements.S_mo_189113
import Mathlib

-- Problem: mo-189113
-- Upstream: https://mathoverflow.net/questions/189113
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189113.main) := by
  classical
  rintro ⟨F, pos, bound⟩
  let E := EuclideanSpace ℝ (Fin 3)
  let U : Set E := {0}ᶜ
  let u : E → ℝ := fun x => if x = 0 then 1 else 0
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  have hf : frontier U = {0} := by
    unfold U
    rw [frontier_compl, frontier, isClosed_singleton.closure_eq, interior_singleton,
      Set.sdiff_empty]
  have hz : ∀ x ∈ U, u x = 0 := fun x hx => if_neg (show x ≠ 0 from hx)
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have byU : y ∈ U := hy
  have h := bound U u ho (by simp [hf, u]) (by
    intro x hx
    simp [hz x hx]) (by
    intro x hx
    apply Finset.sum_eq_zero
    intro i _
    let g : ℝ → E := fun r => WithLp.toLp 2 (Function.update x.ofLp i r)
    have cg : Continuous g := by
      unfold g E
      fun_prop
    have hg : g (x.ofLp i) = x := by simp [g]
    have he : Filter.EventuallyEq (nhds (x.ofLp i)) (fun r => u (g r)) (fun _ => (0 : ℝ)) := by
      apply Filter.Eventually.mono (cg.continuousAt.eventually (ho.eventually_mem
        (show g (x.ofLp i) ∈ U by rwa [hg])))
      exact fun r hr => hz _ hr
    exact he.deriv.deriv_eq.trans (by simp)) 1 one_pos y byU
  rw [hf, Metric.infDist_singleton, hz y byU] at h
  exact (pos 1 _ one_pos (dist_pos.mpr hy)).not_ge h
