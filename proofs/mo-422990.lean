import OMAStatements.S_mo_422990
import Mathlib

-- Problem: mo-422990
-- Upstream: https://mathoverflow.net/questions/422990
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_422990

open OMA.S_mo_422990

private theorem dotSelfNonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem residual {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    let a := dotProduct v e₁
    let b := dotProduct v e₂
    let r := v - a • e₁ - b • e₂
    dotProduct r e₁ = 0 ∧ dotProduct r e₂ = 0 ∧
      dotProduct r r = dotProduct v v - a ^ 2 - b ^ 2 := by
  dsimp only
  rcases h with ⟨h₁, h₂, h₁₂⟩
  have h₂₁ : dotProduct e₂ e₁ = 0 := (dotProduct_comm e₂ e₁).trans h₁₂
  constructor
  · simp [sub_dotProduct, smul_dotProduct, h₁, h₂₁]
  constructor
  · simp [sub_dotProduct, smul_dotProduct, h₂, h₁₂]
  · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      h₁, h₂, h₁₂, h₂₁, dotProduct_comm e₁ v, dotProduct_comm e₂ v, smul_eq_mul]
    ring

private theorem bessel {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v := by
  have hn := dotSelfNonneg (v - dotProduct v e₁ • e₁ - dotProduct v e₂ • e₂)
  rw [(residual v e₁ e₂ h).2.2] at hn
  linarith

private theorem parseval (v e₁ e₂ : Fin 2 → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v := by
  let r := v - dotProduct v e₁ • e₁ - dotProduct v e₂ • e₂
  obtain ⟨hr₁, hr₂, hr⟩ := residual v e₁ e₂ h
  change dotProduct r e₁ = 0 at hr₁
  change dotProduct r e₂ = 0 at hr₂
  change dotProduct r r = _ at hr
  rcases h with ⟨h₁, h₂, h₁₂⟩
  simp only [dotProduct, Fin.sum_univ_two] at h₁ h₂ h₁₂ hr₁ hr₂
  let d := e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0
  have hd : d ^ 2 = 1 := by
    dsimp only [d]
    linear_combination (e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1) * h₁ + h₂ -
      (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * h₁₂
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz] at hd
    norm_num at hd
  have hz₀ : r 0 * d = 0 := by
    dsimp only [d]
    linear_combination e₂ 1 * hr₁ - e₁ 1 * hr₂
  have hz₁ : r 1 * d = 0 := by
    dsimp only [d]
    linear_combination e₁ 0 * hr₂ - e₂ 0 * hr₁
  have hr0 : r = 0 := by
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp hz₀).resolve_right hd0
    · exact (mul_eq_zero.mp hz₁).resolve_right hd0
  rw [hr0, zero_dotProduct] at hr
  linarith

private theorem curvatureNegative {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (grad e₁ e₂ : Fin n → ℝ) (hK : K ≤ 0) (hε : 0 < ε) (h : IsOrthonormalPair e₁ e₂)
    (hH : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u (H.mulVec u)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ < 0 := by
  have nonzero (u : Fin n → ℝ) (hu : dotProduct u u = 1) : u ≠ 0 := by
    intro hz
    rw [hz, zero_dotProduct] at hu
    norm_num at hu
  have htrace := add_pos (hH e₁ (nonzero e₁ h.1)) (hH e₂ (nonzero e₂ h.2.1))
  have hlinear := mul_pos hε htrace
  have hres : 0 ≤ dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 := by
    linarith [bessel grad e₁ e₂ h]
  have hquadratic := mul_nonneg (sq_nonneg ε) hres
  unfold conformalSectionalCurv
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

private theorem curvatureBound {n : ℕ} (K f ε c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (grad e₁ e₂ : Fin n → ℝ) (hK : K ≤ 0) (hε : 0 < ε) (h : IsOrthonormalPair e₁ e₂)
    (hH : ∀ u : Fin n → ℝ, c * dotProduct u u ≤ dotProduct u (H.mulVec u)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ ≤ -2 * c * ε * Real.exp (-2 * ε * f) := by
  have h₁ := hH e₁
  have h₂ := hH e₂
  rw [h.1, mul_one] at h₁
  rw [h.2.1, mul_one] at h₂
  have hlinear := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hε.le
  have hres : 0 ≤ dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 := by
    linarith [bessel grad e₁ e₂ h]
  have hquadratic := mul_nonneg (sq_nonneg ε) hres
  unfold conformalSectionalCurv
  rw [mul_comm (-2 * c * ε)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith

private theorem curvatureTwo (K f ε : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (grad e₁ e₂ : Fin 2 → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv K f ε H grad e₁ e₂ =
      Real.exp (-2 * ε * f) *
        (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂))) := by
  have hres : dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 = 0 := by
    linarith [parseval grad e₁ e₂ h]
  unfold conformalSectionalCurv
  rw [hres, mul_zero, sub_zero]

private theorem factorLimit (f : ℝ) :
    Filter.Tendsto (fun ε : ℝ => Real.exp (2 * ε * f)) (nhds 0) (nhds 1) := by
  have hc : Continuous (fun ε : ℝ => Real.exp (2 * ε * f)) := by fun_prop
  simpa [ContinuousAt] using hc.continuousAt (x := (0 : ℝ))

private theorem monkeyNonpos (x y : ℝ) : monkeySaddleCurv x y ≤ 0 := by
  unfold monkeySaddleCurv
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (sq_nonneg _)

private theorem monkeyZero : monkeySaddleCurv 0 0 = 0 := by
  norm_num [monkeySaddleCurv]

private theorem monkeyNegative (x y ε : ℝ) (e₁ e₂ : Fin 2 → ℝ) (hε : 0 < ε)
    (h : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv (monkeySaddleCurv x y) (x ^ 2 + y ^ 2) ε
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![2 * x, 2 * y] e₁ e₂ < 0 := by
  have hb := curvatureBound (monkeySaddleCurv x y) (x ^ 2 + y ^ 2) ε 2
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![2 * x, 2 * y] e₁ e₂
    (monkeyNonpos x y) hε h (by
      intro u
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul])
  exact hb.trans_lt (mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _))

private theorem monkeyAtOrigin (ε : ℝ) (e₁ e₂ : Fin 2 → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv (monkeySaddleCurv 0 0) 0 ε
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![0, 0] e₁ e₂ = -4 * ε := by
  rw [curvatureTwo _ _ _ _ _ _ _ h, monkeyZero]
  simp [Matrix.smul_mulVec, dotProduct_smul, h.1, h.2.1]
  ring

private theorem ballBound (ε : ℝ) (x e₁ e₂ : Fin 3 → ℝ) (hε : 0 < ε)
    (h : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
      -2 * ε * Real.exp (-ε * dotProduct x x) ∧
    conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ < 0 := by
  have hb := curvatureBound 0 (dotProduct x x / 2) ε 1
    (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ le_rfl hε h (by simp)
  have he : -2 * ε * (dotProduct x x / 2) = -ε * dotProduct x x := by ring
  rw [he, mul_one] at hb
  exact ⟨hb, hb.trans_lt (mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _))⟩

end OMA.Aux_mo_422990

theorem OMA.solution : type_of% @OMA.S_mo_422990.main := by
  open OMA.Aux_mo_422990 in
    exact ⟨bessel, parseval, curvatureNegative, curvatureBound, curvatureTwo, factorLimit,
      ⟨monkeyNonpos, monkeyZero, monkeyNegative, monkeyAtOrigin⟩, ballBound⟩
