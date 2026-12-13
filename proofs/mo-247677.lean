import OMAStatements.S_mo_247677
import Mathlib

-- Problem: mo-247677
-- Upstream: https://mathoverflow.net/questions/247677
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_247677.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i j hij z hz s
    have hs (x : Fin n → ℂ) (k : Fin n) :
        s x k = if k = i then z * x j else if k = j then z⁻¹ * x i else x k := rfl
    constructor
    · apply LinearMap.ext
      intro x
      funext k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hs]
      split_ifs <;> simp_all
    · intro x
      constructor
      · intro h
        simpa [hs] using (congrFun h i).symm
      · intro h
        funext k
        rw [hs]
        split_ifs with a b
        · rw [a, h]
        · rw [b, h, inv_mul_cancel_left₀ hz]
        · rfl
  · intro n i r z hr hz t
    have ht (x : Fin n → ℂ) (k : Fin n) :
        t x k = if k = i then z * x i else x k := rfl
    constructor
    · have hp (m : ℕ) (x : Fin n → ℂ) (k : Fin n) :
          (t ^ m) x k = if k = i then z ^ m * x i else x k := by
        induction m generalizing x with
        | zero => simp; grind
        | succ m ih =>
          rw [pow_succ, Module.End.mul_apply, ih, ht, ht]
          by_cases a : k = i <;> simp [a, pow_succ, mul_assoc]
      apply LinearMap.ext
      intro x
      funext k
      simp [hp, hr]
      grind
    · intro x
      constructor
      · intro h
        have e : z * x i = x i := by simpa [ht] using congrFun h i
        exact (mul_eq_zero.mp (show (z - 1) * x i = 0 by rw [sub_mul, e, one_mul, sub_self])).resolve_left
          (sub_ne_zero.mpr hz)
      · intro h
        funext k
        by_cases a : k = i <;> simp [ht, a, h]
  · intro w hw s t
    have hn : w ≠ 1 := by
      intro e
      rw [e] at hw
      norm_num at hw
    have mm (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
        (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
      exact Fin.sum_univ_two (fun k => A i k * B k j)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ, sq]
      ext i j
      simp only [mm]
      fin_cases i <;> fin_cases j <;>
        simp [s]
      grind
    · rw [pow_succ, sq]
      ext i j
      simp only [mm]
      fin_cases i <;> fin_cases j <;>
        simp [t] <;>
        grind
    · intro h
      exact hn (by simpa [s] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) h)
    · intro h
      have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
      norm_num [t, Matrix.one_apply] at e
      grind
    · ext i j
      simp only [mm]
      fin_cases i <;> fin_cases j <;>
        simp [s, t] <;>
        grind
    · intro v
      rw [funext_iff, Fin.forall_fin_two]
      norm_num [s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      grind
    · intro v
      rw [funext_iff, Fin.forall_fin_two]
      norm_num [t, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      grind
