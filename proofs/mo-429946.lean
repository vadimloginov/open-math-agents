import OMAStatements.S_mo_429946
import Mathlib

-- Problem: mo-429946
-- Upstream: https://mathoverflow.net/questions/429946
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_429946.main := by
  constructor
  · intro R σ _
    exact (Algebra.FormallySmooth.iff_comp_surjective (R := R) (A := (MvPolynomial σ R))).mp inferInstance
  · intro R A B _ _ _ _ _ _ _ hA hB
    let := (Algebra.FormallySmooth.iff_comp_surjective (R := R) (A := A)).mpr hA
    let := (Algebra.FormallySmooth.iff_comp_surjective (R := A) (A := B)).mpr hB
    exact (Algebra.FormallySmooth.iff_comp_surjective (R := R) (A := B)).mp
      (Algebra.FormallySmooth.comp R A B)
