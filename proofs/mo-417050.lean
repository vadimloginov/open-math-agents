import OMAStatements.S_mo_417050
import Mathlib

-- Problem: mo-417050
-- Upstream: https://mathoverflow.net/questions/417050
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux417050
open OMA.S_mo_417050

theorem reduced_iff (V : Finset P) (T : Affine.Triangle ℝ P) (i : Fin 3) :
    T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points i) ↔
      ∀ m ∈ V, m ∉ Set.range T.points → T.circumradius ≤ dist m T.circumcenter := by
  simp only [reducedCell, halfSpace, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_sdiff,
    Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range,
    Affine.Simplex.dist_circumcenter_eq_circumradius', dist_comm _ T.circumcenter]
  constructor
  · intro h m hm hn
    exact h m ⟨hm, hn⟩
  · intro h m ⟨hm, hn⟩
    exact h m hm hn

theorem voronoi_iff (V : Finset P) (T : Affine.Triangle ℝ P) (i : Fin 3) :
    T.circumcenter ∈ voronoiCell V (T.points i) ↔
      ∀ m ∈ V, m ∉ Set.range T.points → T.circumradius ≤ dist m T.circumcenter := by
  simp only [voronoiCell, halfSpace, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_erase,
    Set.mem_range, Affine.Simplex.dist_circumcenter_eq_circumradius',
    dist_comm _ T.circumcenter]
  constructor
  · intro h m hm hn
    exact h m ⟨fun e => hn ⟨i, e.symm⟩, hm⟩
  · intro h m ⟨hne, hm⟩
    by_cases hr : ∃ j, T.points j = m
    · obtain ⟨j, rfl⟩ := hr
      exact (T.dist_circumcenter_eq_circumradius' j).ge
    · exact h m hm hr

end OMA.Aux417050

theorem OMA.solution : type_of% @OMA.S_mo_417050.main := by
  intro V T _
  refine ⟨fun i => ?_, ?_, fun i j => ?_, fun i => ?_⟩
  · rw [OMA.Aux417050.voronoi_iff, OMA.Aux417050.reduced_iff]
  · simp only [OMA.Aux417050.voronoi_iff, OMA.Aux417050.reduced_iff]
  · rw [OMA.Aux417050.reduced_iff, OMA.Aux417050.reduced_iff]
  · exact OMA.Aux417050.reduced_iff V T i
