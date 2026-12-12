import OMAStatements.S_mo_114697
import Mathlib

-- Problem: mo-114697
-- Upstream: https://mathoverflow.net/questions/114697
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_114697.main := by
  intro V _ _ k m u H v b b' C A hv hb ha
  let e := Pi.basisFun ℝ (Fin k ⊕ Fin m)
  let L := e.constr ℝ (Sum.elim v b)
  let D := Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 C A
  have hL : (fun i => L (D i)) = Sum.elim v b' := by
    funext i
    dsimp [L]
    rw [Module.Basis.constr_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_sum_type]
    cases i with
    | inl i => simp [e, D, Matrix.one_apply, ite_smul]
    | inr i => simp [e, D, hb]
  have hD : e.toMatrix D = D.transpose := by
    ext i j
    exact Pi.basisFun_repr ℝ _ (D j) i
  have hu : u (Sum.elim v b') = u (Sum.elim v b) * A.det := by
    have h := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det e (u.compLinearMap L)) D
    change (u.compLinearMap L) D = (u.compLinearMap L) e * e.det D at h
    change u (fun i => L (D i)) = u (fun i => L (e i)) * (e.toMatrix D).det at h
    rw [hD, Matrix.det_transpose, hL] at h
    simpa [L, D, Matrix.det_fromBlocks_zero₁₂] using h
  let G := Matrix.of fun i j => H (b i) (b j)
  have hg : (Matrix.of fun i j => H (b' i) (b' j)) = A * (G * A.transpose) := by
    ext i j
    simp [hb, map_sum, LinearMap.sum_apply, fun r x => (hv r x).1,
      fun r x => (hv r x).2, Matrix.mul_apply, G, mul_comm]
  rw [hu, hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show A.det * (G.det * A.det) = A.det ^ 2 * G.det by ring,
    abs_mul, abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (abs_nonneg _), mul_comm _ |A.det|, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]
