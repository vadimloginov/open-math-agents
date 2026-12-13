import OMAStatements.S_mo_231743
import Mathlib

-- Problem: mo-231743
-- Upstream: https://mathoverflow.net/questions/231743
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_231743.main := by
  intro k V G _ _ _ _ ρ hone hscalar hfixed m T hact hperm
  cases m with
  | zero =>
    refine ⟨0, ?_⟩
    apply LinearMap.ext
    intro x
    funext i
    exact Fin.elim0 i
  | succ n =>
    let S : V →ₗ[k] V :=
      { toFun := fun v => T (fun _ => v) 0
        map_add' := by
          intro v w
          exact congrFun (T.map_add (fun _ => v) (fun _ => w)) 0
        map_smul' := by
          intro c v
          exact congrFun (T.map_smul c (fun _ => v)) 0 }
    obtain ⟨c, hc⟩ := hscalar S (by
      intro g
      apply LinearMap.ext
      intro v
      exact hact (fun _ => g) (fun _ => v) 0)
    refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro x
    funext i
    let y : Fin (n + 1) → V := fun _ => x i
    have hz : T (x - y) i = 0 := by
      apply hfixed
      intro g
      have h := hact (fun j => if j = i then g else 1) (x - y) i
      have he : (fun j => ρ (if j = i then g else 1) ((x - y) j)) = x - y := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [y]
        · simp [hj, hone]
      rw [he, if_pos rfl] at h
      exact h.symm
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at hz
    have hp := hperm (Equiv.swap 0 i) y 0
    rw [Equiv.swap_apply_left] at hp
    change T x i = c • x i
    rw [hz, ← hp]
    exact LinearMap.congr_fun hc (x i)
