import OMAStatements.S_mo_253356
import Mathlib

-- Problem: mo-253356
-- Upstream: https://mathoverflow.net/questions/253356
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux253356

open Matrix

lemma real_contra (a b c d e f : ℝ) (h1 : a * a + b * c = -1) (h2 : d * d + e * f = -1)
    (h3 : 2 * (a * d) + b * f + c * e = 0) : False := by
  have hbc : b * c = -1 - a * a := by linarith
  have hef : e * f = -1 - d * d := by linarith
  have hs : b * f + c * e = -2 * (a * d) := by linarith
  have key : (b * f + c * e) ^ 2 - (b * f - c * e) ^ 2 = 4 * ((b * c) * (e * f)) := by ring
  rw [hs, hbc, hef] at key
  nlinarith [sq_nonneg (b * f - c * e), sq_nonneg a, sq_nonneg d]

lemma conj_trace (g : GL (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).trace
      = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have : ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [this, Matrix.one_mul]

lemma conj_det (g : GL (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).det
      = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (det _) (det M), mul_assoc, ← Matrix.det_mul]
  have : (g : Matrix (Fin 2) (Fin 2) ℂ) * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [this, Matrix.det_one, mul_one]

lemma conj_mul (g : GL (Fin 2) ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) *
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * N * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      = (g : Matrix (Fin 2) (Fin 2) ℂ) * (M * N) * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)), this, Matrix.one_mul]

end OMA.Aux253356

open OMA.Aux253356 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  refine ⟨!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0], ?_, ?_, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.trace_fin_two]
  · rintro R hR ⟨g, hA, hB⟩
    set P := (g : Matrix (Fin 2) (Fin 2) ℂ) * !![Complex.I, 0; 0, -Complex.I] *
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) with hP
    set Q := (g : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] *
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) with hQ
    have tP : P.trace = 0 := by rw [hP, conj_trace]; simp [Matrix.trace_fin_two]
    have tQ : Q.trace = 0 := by rw [hQ, conj_trace]; simp [Matrix.trace_fin_two]
    have dP : P.det = 1 := by rw [hP, conj_det]; simp [Matrix.det_fin_two]
    have dQ : Q.det = 1 := by rw [hQ, conj_det]; simp [Matrix.det_fin_two]
    have tPQ : (P * Q).trace = 0 := by
      rw [hP, hQ, conj_mul, conj_trace]
      simp [Matrix.trace_fin_two]
    rw [Matrix.trace_fin_two] at tP tQ
    rw [Matrix.det_fin_two] at dP dQ
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at tPQ
    have im : ∀ i j, (P i j).im = 0 ∧ (Q i j).im = 0 := fun i j => ⟨hR _ (hA i j), hR _ (hB i j)⟩
    have r1 := congrArg Complex.re tP
    have r2 := congrArg Complex.re tQ
    have r3 := congrArg Complex.re dP
    have r4 := congrArg Complex.re dQ
    have r5 := congrArg Complex.re tPQ
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.zero_re, Complex.one_re,
      (im 0 0).1, (im 0 1).1, (im 1 0).1, (im 1 1).1, (im 0 0).2, (im 0 1).2, (im 1 0).2,
      (im 1 1).2, mul_zero, sub_zero] at r1 r2 r3 r4 r5
    have e1 : (P 1 1).re = -(P 0 0).re := by linarith
    have e2 : (Q 1 1).re = -(Q 0 0).re := by linarith
    rw [e1] at r3 r5
    rw [e2] at r4 r5
    exact real_contra (P 0 0).re (P 0 1).re (P 1 0).re (Q 0 0).re (Q 0 1).re (Q 1 0).re
      (by linarith) (by linarith) (by linarith)
