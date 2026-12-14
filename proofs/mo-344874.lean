import OMAStatements.S_mo_344874
import Mathlib

-- Problem: mo-344874
-- Upstream: https://mathoverflow.net/questions/344874
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_344874 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344874.main) := by
  intro h
  let t : ℝ := Real.sqrt 3
  have ht : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have tr : triangle (-1, 0) (1, 0) (0, t) := by
    simp [triangle, show t ≠ 0 from ne_of_gt (Real.sqrt_pos.2 (by norm_num))]
  obtain ⟨p, _, hp, hd⟩ := h _ _ _ tr
  let q : MvPolynomial (Fin 2) ℝ :=
    X 0 * (X 0 - C t * X 1 + C 1) * (X 0 + C t * X 1 - C 1)
  have hn : q ≠ 0 := by
    intro he
    have e := congrArg (MvPolynomial.eval ![(2 : ℝ), 0]) he
    norm_num [q] at e
  have hv : vanishesOnProjections (-1, 0) (1, 0) (0, t) q := by
    rintro ⟨x, y⟩ ⟨z, u, v, w, k, _, _, _, _, _, hu, hv, hw, hab, hbc, hca⟩
    simp only [sqDist] at hu hv hw hab hbc hca
    have e₁ : (u - w) * (u + w - 2 * k * v) = 0 := by
      linarith
    have e₂ : (v - u) * (v + u - 2 * k * w) = 0 := by
      linarith
    have e₃ : (w - v) * (w + v - 2 * k * u) = 0 := by
      linarith
    have eq : u = v ∨ v = w ∨ u = w := by
      by_contra! ne
      have a := (mul_eq_zero.mp e₁).resolve_left (sub_ne_zero.mpr ne.2.2)
      have b := (mul_eq_zero.mp e₂).resolve_left (sub_ne_zero.mpr ne.1.symm)
      have c := (mul_eq_zero.mp e₃).resolve_left (sub_ne_zero.mpr ne.2.1.symm)
      have d : (w - v) * (1 + 2 * k) = 0 := by linarith
      have f := (mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr ne.2.1.symm)
      nlinarith
    simp only [q, map_mul, map_add, map_sub, eval_X, eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_eq_zero]
    rcases eq with e | e | e
    · left; left; linarith [congrArg (fun r : ℝ => r ^ 2) e]
    · left; right; linarith [congrArg (fun r : ℝ => r ^ 2) e]
    · right; linarith [congrArg (fun r : ℝ => r ^ 2) e]
  have low := totalDegree_le_of_dvd_of_isDomain ((hd q).mp hv) hn
  have high : q.totalDegree ≤ 3 := by
    have a := totalDegree_mul (C t : MvPolynomial (Fin 2) ℝ) (X 1)
    have b := totalDegree_sub (X (0 : Fin 2)) (C t * X 1)
    have c := totalDegree_add (X (0 : Fin 2)) (C t * X 1)
    have d := totalDegree_add (X (0 : Fin 2) - C t * X 1) (C 1)
    have e := totalDegree_sub (X (0 : Fin 2) + C t * X 1) (C 1)
    have f := totalDegree_mul (X (0 : Fin 2)) (X 0 - C t * X 1 + C 1)
    unfold q
    refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C, totalDegree_X] at a b c d e f
    omega
  omega
