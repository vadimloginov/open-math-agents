import OMAStatements.S_mo_333717
import Mathlib

-- Problem: mo-333717
-- Upstream: https://mathoverflow.net/questions/333717
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_333717.main := by
  intro X _ R _ _ _ _ h
  obtain ⟨a, b, ha, _, ⟨x, hx⟩, ⟨y, hy⟩, hab, _⟩ :=
    isClopen_univ.not_isPreconnected_iff.mp h
  let e : C(X, R) := ⟨a.indicator (fun _ => 1), ha.continuous_indicator continuous_const⟩
  have ex : e x = 1 := Set.indicator_of_mem hx (fun _ => (1 : R))
  have ey : e y = 0 := Set.indicator_of_notMem (Set.disjoint_left.mp hab · hy) (fun _ => (1 : R))
  refine ⟨e, ?_, ?_, ?_⟩
  · ext z
    change e z * e z = e z
    by_cases hz : z ∈ a
    · have ez : e z = 1 := Set.indicator_of_mem hz (fun _ => (1 : R))
      simp [ez]
    · have ez : e z = 0 := Set.indicator_of_notMem hz (fun _ => (1 : R))
      simp [ez]
  · intro k _ hk
    have he := DFunLike.congr_fun hk x
    simp [ContinuousMap.pow_apply, ex] at he
  · rintro ⟨r, hr⟩
    rw [hr] at ex ey
    exact one_ne_zero (ex.symm.trans ey)
