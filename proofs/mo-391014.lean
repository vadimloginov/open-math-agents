import OMAStatements.S_mo_391014
import Mathlib

-- Problem: mo-391014
-- Upstream: https://mathoverflow.net/questions/391014
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_391014

open OMA.S_mo_391014

lemma inhabited_of_mem {K : Set ℂ} {z : ℂ} (hz : z ∈ polyHull K) : K.Nonempty := by
  by_contra h
  have he := Set.not_nonempty_iff_eq_empty.mp h
  have h1 := hz 1
  simp [he, Real.sSup_empty] at h1
  exact one_pos.not_ge h1

lemma bounded {K : Set ℂ} (h : IsCompact K) (p : Polynomial ℂ) :
    BddAbove ((fun w => ‖p.eval w‖) '' K) :=
  (h.image p.continuous.norm).bddAbove

lemma extensive {K : Set ℂ} (h : IsCompact K) : K ⊆ polyHull K := by
  intro z hz p
  exact le_csSup (bounded h p) ⟨z, hz, rfl⟩

end OMA.Aux_mo_391014

open OMA.S_mo_391014 OMA.Aux_mo_391014

theorem OMA.solution : type_of% @OMA.S_mo_391014.main := by
  refine ⟨fun _ h => extensive h, ?_, ?_, ?_⟩
  · intro K L hL hKL z hz p
    exact (hz p).trans (csSup_le ((inhabited_of_mem hz).image _) (by
      rintro _ ⟨w, hw, rfl⟩
      exact extensive hL (hKL hw) p))
  · intro K hK
    apply Set.Subset.antisymm
    · intro z hz p
      exact (hz p).trans (csSup_le ((inhabited_of_mem hz).image _) (by
        rintro _ ⟨w, hw, rfl⟩
        exact hw p))
    · intro z hz p
      apply le_csSup _ (Set.mem_image_of_mem _ hz)
      refine ⟨sSup ((fun w => ‖p.eval w‖) '' K), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hw p
  · intro c r
    refine Set.Subset.antisymm ?_ (extensive (isCompact_closedBall c r))
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h := hz (Polynomial.X - Polynomial.C c)
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    apply h.trans
    apply csSup_le ((inhabited_of_mem hz).image _)
    rintro _ ⟨w, hw, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at hw
