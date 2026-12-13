import OMAStatements.S_mo_408083
import Mathlib

-- Problem: mo-408083
-- Upstream: https://mathoverflow.net/questions/408083
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_408083.main := by
  intro R L _ _ _ B hs hi C
  have cyc (x y z : L) : C x y z = C y z x :=
    (hi x y z).trans (hs x ⁅y, z⁆)
  have swap (x y z : L) : C y x z = -C x y z := by
    dsimp [C]
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    exact ⟨swap x y z, (cyc x z y).trans ((swap y z x).trans
      (congrArg Neg.neg (cyc x y z).symm)),
      (swap y z x).trans (congrArg Neg.neg (cyc x y z).symm),
      cyc x y z, (cyc x y z).trans (cyc y z x)⟩
  · have zero (x y : L) : C x x y = 0 := by simp [C]
    intro x y
    exact ⟨zero x y, (cyc x y y).trans (zero y x),
      (cyc x x y).symm.trans (zero x y)⟩
  · intro x y z w
    have h := congrArg (fun t : L => B t w) (lie_jacobi z x y)
    rw [← lie_skew z ⁅x, y⁆, ← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆] at h
    simpa only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      map_zero, LinearMap.zero_apply, ← neg_add, neg_eq_zero] using h
