import OMAStatements.S_mo_153729
import Mathlib

-- Problem: mo-153729
-- Upstream: https://mathoverflow.net/questions/153729
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_153729.main := by
  constructor
  · intro R _ ι A B C _ _ _ _ _ _ f g
    refine ⟨fun h => Finsupp.mapRange_injective f (map_zero f) h,
      fun h => Finsupp.mapRange_surjective g (map_zero g) h, ?_⟩
    intro h
    ext x
    rw [LinearMap.mem_ker, Finsupp.ext_iff]
    change (∀ i, g (x i) = 0) ↔ x ∈ Set.range (Finsupp.mapRange f (map_zero f))
    rw [Finsupp.range_mapRange]
    change (∀ i, g (x i) = 0) ↔ ∀ i, x i ∈ LinearMap.range f
    simp only [← h, LinearMap.mem_ker]
  · intro k _ n V _ _ _ M _ _ _ d ε hs hz ht he hd
    let a : Fin (n + 1) → ℤ := Fin.cases (Module.finrank k M : ℤ)
      (fun j => (Module.finrank k (LinearMap.range (d j)) : ℤ))
    let b : Fin (n + 1) → ℤ := Fin.cases (Module.finrank k (LinearMap.ker ε) : ℤ)
      (fun j => (Module.finrank k (LinearMap.ker (d j)) : ℤ))
    have dim (j : Fin (n + 1)) : (Module.finrank k (V j) : ℤ) = a j + b j := by
      cases j using Fin.cases with
      | zero =>
        have e := ε.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hs, finrank_top] at e
        simpa [a, b] using congrArg (fun t : ℕ => (t : ℤ)) e.symm
      | succ i =>
        simpa [a, b] using congrArg (fun t : ℕ => (t : ℤ))
          (d i).finrank_range_add_finrank_ker.symm
    have link (j : Fin n) : b j.castSucc = a j.succ := by
      obtain ⟨_ | i, hi⟩ := j
      · change (Module.finrank k (LinearMap.ker ε) : ℤ) =
          (Module.finrank k (LinearMap.range (d ⟨0, hi⟩)) : ℤ)
        rw [he hi]
        rfl
      · change (Module.finrank k (LinearMap.ker (d ⟨i, by omega⟩)) : ℤ) =
          (Module.finrank k (LinearMap.range (d ⟨i + 1, hi⟩)) : ℤ)
        rw [hd _ hi]
        rfl
    have last : b (Fin.last n) = 0 := by
      cases n with
      | zero => simp [b, Fin.last, LinearMap.ker_eq_bot.mpr (hz rfl)]
      | succ m =>
        change (Module.finrank k (LinearMap.ker (d (Fin.last m))) : ℤ) = 0
        rw [LinearMap.ker_eq_bot.mpr (ht _ rfl)]
        simp
    simp only [dim, mul_add, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j : Fin (n + 1) =>
      (-1 : ℤ) ^ j.val * b j)]
    have first : a 0 = (Module.finrank k M : ℤ) := rfl
    simp [first, last, link, pow_succ, Finset.sum_neg_distrib]
