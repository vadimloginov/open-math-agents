import OMAStatements.S_mo_322397
import Mathlib

-- Problem: mo-322397
-- Upstream: https://mathoverflow.net/questions/322397
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_322397.main := by
  classical
  intro E A f hsep
  let d := OMA.S_mo_322397.sepDist f hsep
  have diag (x : E) : d x x = 0 := by
    simp [d, OMA.S_mo_322397.sepDist]
  have pos (x y : E) (h : x ≠ y) : 0 < d x y := by
    simp only [d, OMA.S_mo_322397.sepDist, dif_neg h]
    positivity
  have nn (x y : E) : 0 ≤ d x y := by
    by_cases h : x = y
    · subst y
      exact (diag x).ge
    exact (pos x y h).le
  have bound (x y : E) (n : ℕ) (h : f n x ≠ f n y) :
      (1 : ℝ) / ((n : ℝ) + 1) ≤ d x y := by
    have ne : x ≠ y := fun e => h (congrArg (f n) e)
    simp only [d, OMA.S_mo_322397.sepDist, dif_neg ne]
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.find_min' (hsep x y ne) h)) _
  have rev (x y : E) : d x y ≤ d y x := by
    by_cases h : x = y
    · subst y
      exact le_rfl
    change OMA.S_mo_322397.sepDist f hsep x y ≤ d y x
    rw [OMA.S_mo_322397.sepDist, dif_neg h]
    exact bound y x _ (Nat.find_spec (hsep x y h)).symm
  refine ⟨nn, ?_, fun x y => le_antisymm (rev x y) (rev y x), ?_⟩
  · intro x y
    exact ⟨fun e => Classical.byContradiction fun h => (pos x y h).ne' e, fun e => e ▸ diag x⟩
  · intro x y z
    change d x z ≤ max (d x y) (d y z)
    by_cases h : x = z
    · subst z
      rw [diag]
      exact le_max_of_le_left (nn x y)
    change OMA.S_mo_322397.sepDist f hsep x z ≤ max (d x y) (d y z)
    rw [OMA.S_mo_322397.sepDist, dif_neg h]
    let n := Nat.find (hsep x z h)
    have diff : f n x ≠ f n z := Nat.find_spec (hsep x z h)
    by_cases e : f n x = f n y
    · exact le_max_of_le_right (bound y z n (fun eq => diff (e.trans eq)))
    exact le_max_of_le_left (bound x y n e)
