import OMAStatements.S_mo_296284
import Mathlib

-- Problem: mo-296284
-- Upstream: https://mathoverflow.net/questions/296284
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_296284.main := by
  intro R _ _ _ C _ _ _ _ d hd
  have split (n : ℕ) : ∃ p : C n →ₗ[R] LinearMap.ker (d n),
      ∀ z : LinearMap.ker (d n), p z.val = z := by
    let f := (d n).rangeRestrict
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩))
    have h (x : C n) : ((LinearMap.id : C n →ₗ[R] C n) - s.comp f) x ∈ LinearMap.ker (d n) := by
      change d n (x - s (f x)) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun hs (f x)).symm
    refine ⟨((LinearMap.id : C n →ₗ[R] C n) - s.comp f).codRestrict _ h, fun z => ?_⟩
    have hz : f z.val = 0 := Subtype.ext z.property
    apply Subtype.ext
    change z.val - s (f z.val) = z.val
    rw [hz, map_zero, sub_zero]
  choose p hp using split
  let B (n : ℕ) := (LinearMap.range (d n)).comap (LinearMap.ker (d (n+1))).subtype
  let φ : ∀ n, C n →ₗ[R] OMA.S_mo_296284.cohom d n
    | 0 => p 0
    | n+1 => (B n).mkQ.comp (p (n+1))
  refine ⟨φ, ?_, hp 0, ?_⟩
  · intro n x
    let z : LinearMap.ker (d (n+1)) := ⟨d n x, hd n x⟩
    change (B n).mkQ (p (n+1) z.val) = 0
    rw [hp]
    exact (Submodule.Quotient.mk_eq_zero (B n)).mpr ⟨x, rfl⟩
  · intro n z
    exact congrArg (B n).mkQ (hp (n+1) z)
