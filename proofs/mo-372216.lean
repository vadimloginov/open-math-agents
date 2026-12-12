import OMAStatements.S_mo_372216
import Mathlib

-- Problem: mo-372216
-- Upstream: https://mathoverflow.net/questions/372216
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_372216.main := by
  intro n σ φ x dσ J DZ hx hφ hσ hJ hD
  have hd : HasDerivAt (fun t => (J t).det) (Matrix.trace DZ) 0 := by
    simp only [Matrix.det_apply']
    let D := fun p : Equiv.Perm (Fin n) => if p = 1 then Matrix.trace DZ else 0
    have hsum : (∑ p, D p) = Matrix.trace DZ := by simp [D]
    rw [← hsum]
    apply HasDerivAt.fun_sum
    intro p _
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => J t (p i) i) (f' := fun i => DZ (p i) i)
      (fun i _ => hD (p i) i)
    have hs := hp.const_mul (↑(↑(Equiv.Perm.sign p) : ℤ) : ℝ)
    rw [hJ] at hs
    by_cases he : p = 1
    · subst p
      have hone (i : Fin n) : (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin n) (Fin n) ℝ) ((1 : Equiv.Perm (Fin n)) j) j) = 1 := Finset.prod_eq_one fun j _ => Matrix.one_apply_eq j
      simpa [D, Matrix.trace, hone] using hs
    have hz (i : Fin n) :
        (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin n) (Fin n) ℝ) (p j) j) = 0 := by
      have hm : ∃ j, j ≠ i ∧ p j ≠ j := by
        by_contra! h
        apply he
        apply Equiv.ext
        intro j
        change p j = j
        by_cases hj : j = i
        · subst j
          by_contra hi
          exact hi (p.injective (h (p i) hi))
        exact h j hj
      obtain ⟨j, hji, hj⟩ := hm
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        (Matrix.one_apply_ne hj)
    simpa [D, he, hz] using hs
  convert (hσ.div_const (σ x)).mul hd using 1 <;> try rfl
  rw [hφ, hJ, Matrix.det_one]
  field_simp
