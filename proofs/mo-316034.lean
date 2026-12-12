import OMAStatements.S_mo_316034
import Mathlib

-- Problem: mo-316034
-- Upstream: https://mathoverflow.net/questions/316034
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_316034
open OMA.S_mo_316034

lemma gram (k : Fin 4 → Fin 3 → ℝ) :
    (Matrix.of fun i j => lorentz (k i) (k j)).det = 0 := by
  let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of k
  let B : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j =>
    if i = 0 then k j i else -k j i
  have he : (Matrix.of fun i j => lorentz (k i) (k j)) = A * B := by
    ext i j
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ, lorentz, sub_eq_add_neg]
    ring
  rw [he]
  by_contra h
  have ht := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero h] at ht
  simp at ht

lemma squared (a b c d : Fin 3 → ℝ)
    (ha : isLightlike a) (hb : isLightlike b) (hc : isLightlike c) (hd : isLightlike d) :
    (lorentz a b * lorentz c d + lorentz a d * lorentz b c - lorentz a c * lorentz b d)^2 =
      4 * lorentz a b * lorentz c d * lorentz a d * lorentz b c := by
  have h := gram ![a,b,c,d]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at h
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply] at h
  have comm (x y : Fin 3 → ℝ) : lorentz x y = lorentz y x := by unfold lorentz; ring
  unfold isLightlike at ha hb hc hd
  norm_num [Fin.succAbove, Fin.lt_def, ha, hb, hc, hd, comm b a, comm c a,
    comm d a, comm c b, comm d b, comm d c] at h
  simp only [show ![a,b,c,d] 2 = c from rfl, show ![a,b,c,d] 3 = d from rfl,
    show ![b,c,d] 2 = d from rfl, show (2 : Fin 3).castSucc = 2 from rfl,
    hc, hd, comm c a, comm d a, comm c b, comm d b, comm d c] at h
  linear_combination h

lemma scale (u v : Fin 3 → ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lambdaLen (x • u) (y • v) = Real.sqrt x * Real.sqrt y * lambdaLen u v := by
  unfold lambdaLen
  rw [show lorentz (x • u) (y • v) = x * y * lorentz u v by
        simp [lorentz]; ring, Real.sqrt_mul (mul_pos hx hy).le, Real.sqrt_mul hx.le]

lemma signed (x y z : ℝ) (h : (x^2 + y^2 - z^2)^2 = 4*x^2*y^2) :
    (x+y-z)*(x-y+z)*(-x+y+z)*(x+y+z) = 0 := by
  linear_combination -h

end OMA.Aux_mo_316034

open OMA.S_mo_316034 OMA.Aux_mo_316034 in
theorem OMA.solution : type_of% @OMA.S_mo_316034.main := by
  refine ⟨?_, squared, ?_⟩
  · intro a b c d w x y z hw hx hy hz
    unfold crossRatio
    rw [scale a b hw hx, scale c d hy hz, scale a d hw hz, scale b c hx hy]
    let t := Real.sqrt w * Real.sqrt x * Real.sqrt y * Real.sqrt z
    have ht : t ≠ 0 := by unfold t; positivity
    symm
    refine (mul_div_mul_left _ _ ht).symm.trans ?_
    unfold t
    congr 1 <;> ring
  · intro a b c d ha hb hc hd hab hcd had hbc hac hbd
    rw [neg_mul]
    apply signed
    unfold lambdaLen
    simp only [mul_pow, Real.sq_sqrt hab, Real.sq_sqrt hcd,
      Real.sq_sqrt had, Real.sq_sqrt hbc, Real.sq_sqrt hac, Real.sq_sqrt hbd]
    linear_combination squared a b c d ha hb hc hd
