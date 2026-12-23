import OMAStatements.S_mo_479897
import Mathlib

-- Problem: mo-479897
-- Upstream: https://mathoverflow.net/questions/479897
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace X479897
open OMA.S_mo_479897 Filter
open scoped ContDiff Topology

noncomputable def F (z : ℝ × ℝ) : ℝ := 24 * (2 * z.2 ^ 2 - (1 + z.2 - 2 * z.2 ^ 2) * Real.cos z.1)
noncomputable def P (z : ℝ × ℝ) : ℝ := 24 * ((1 + z.2 - 2 * z.2 ^ 2) * Real.sin z.1)
noncomputable def Q (z : ℝ × ℝ) : ℝ := 24 * (4 * z.2 - (1 - 4 * z.2) * Real.cos z.1)
noncomputable def R (z : ℝ × ℝ) : ℝ := 24 * ((1 + z.2 - 2 * z.2 ^ 2) * Real.cos z.1)
noncomputable def S (z : ℝ × ℝ) : ℝ := 24 * ((1 - 4 * z.2) * Real.sin z.1)
noncomputable def W (z : ℝ × ℝ) : ℝ := 24 * (4 + 4 * Real.cos z.1)

def HP (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (a b : ℝ) : Prop :=
  HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) z

theorem HP.p0 {f z a b} (h : HP f z a b) : pderiv 0 f z = a := by
  unfold pderiv; rw [HasFDerivAt.fderiv h]; simp
theorem HP.p1 {f z a b} (h : HP f z a b) : pderiv 1 f z = b := by
  unfold pderiv; rw [HasFDerivAt.fderiv h]; simp
theorem HP.congr {f z a b a' b'} (h : HP f z a b) (h1 : a = a') (h2 : b = b') : HP f z a' b' := by
  subst h1 h2; exact h
theorem HP.mul {f g z a b c d} (h : HP f z a b) (k : HP g z c d) :
    HP (fun w => f w * g w) z (f z * c + g z * a) (f z * d + g z * b) := by
  unfold HP at *
  have t := HasFDerivAt.mul h k
  exact t.congr_fderiv (by ext <;> simp)
theorem HP.add {f g z a b c d} (h : HP f z a b) (k : HP g z c d) :
    HP (fun w => f w + g w) z (a + c) (b + d) := by
  unfold HP at *
  have t := HasFDerivAt.add h k
  exact t.congr_fderiv (by ext <;> simp)
theorem HP.sub {f g z a b c d} (h : HP f z a b) (k : HP g z c d) :
    HP (fun w => f w - g w) z (a - c) (b - d) := by
  unfold HP at *
  have t := HasFDerivAt.sub h k
  exact t.congr_fderiv (by ext <;> simp)
theorem HP.const (c : ℝ) (z) : HP (fun _ => c) z 0 0 := by
  unfold HP
  have t := hasFDerivAt_const (𝕜 := ℝ) c z
  exact t.congr_fderiv (by ext <;> simp)
theorem HP.snd (z) : HP (fun w => w.2) z 0 1 := by
  unfold HP
  have t := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  exact t.congr_fderiv (by ext <;> simp)
theorem HP.comp1 {f : ℝ → ℝ} {z : ℝ × ℝ} {a} (h : HasDerivAt f a z.1) : HP (fun w => f w.1) z a 0 := by
  unfold HP
  have t := h.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  exact t.congr_fderiv (by ext <;> simp)
theorem HP.div {f g z a b c d} (h : HP f z a b) (k : HP g z c d) (h0 : g z ≠ 0) :
    HP (fun w => f w / g w) z ((a * g z - f z * c) / g z ^ 2) ((b * g z - f z * d) / g z ^ 2) := by
  have hi : HP (fun w => (g w)⁻¹) z (-c / g z ^ 2) (-d / g z ^ 2) := by
    unfold HP at *
    have t := (hasDerivAt_inv h0).hasFDerivAt.comp z k
    exact t.congr_fderiv (by ext <;> simp <;> ring)
  have := h.mul hi
  simp only [div_eq_mul_inv] at this ⊢
  refine this.congr ?_ ?_ <;> field_simp <;> ring

theorem hcos (z : ℝ × ℝ) : HP (fun w => Real.cos w.1) z (-Real.sin z.1) 0 :=
  HP.comp1 (Real.hasDerivAt_cos z.1)
theorem hsin (z : ℝ × ℝ) : HP (fun w => Real.sin w.1) z (Real.cos z.1) 0 :=
  HP.comp1 (Real.hasDerivAt_sin z.1)
theorem hphi (z : ℝ × ℝ) : HP (fun w => 1 + w.2 - 2 * w.2 ^ 2) z 0 (1 - 4 * z.2) := by
  have := ((HP.const 1 z).add (HP.snd z)).sub ((HP.const 2 z).mul ((HP.snd z).mul (HP.snd z)))
  simp only [← pow_two] at this
  refine this.congr ?_ ?_ <;> ring
theorem hlin (z : ℝ × ℝ) : HP (fun w => 1 - 4 * w.2) z 0 (-4) := by
  refine ((HP.const 1 z).sub ((HP.const 4 z).mul (HP.snd z))).congr ?_ ?_ <;> ring

theorem hF (z) : HP F z (P z) (Q z) := by
  have := (HP.const 24 z).mul (((HP.const 2 z).mul ((HP.snd z).mul (HP.snd z))).sub ((hphi z).mul (hcos z)))
  simp only [← pow_two] at this
  refine this.congr ?_ ?_ <;> simp only [P, Q] <;> ring
theorem hP (z) : HP P z (R z) (S z) := by
  refine ((HP.const 24 z).mul ((hphi z).mul (hsin z))).congr ?_ ?_ <;> simp only [R, S] <;> ring
theorem hQ (z) : HP Q z (S z) (W z) := by
  refine ((HP.const 24 z).mul (((HP.const 4 z).mul (HP.snd z)).sub ((hlin z).mul (hcos z)))).congr ?_ ?_ <;>
    simp only [S, W] <;> ring
theorem hS (z) : HP S z (24 * ((1 - 4 * z.2) * Real.cos z.1)) (-96 * Real.sin z.1) := by
  refine ((HP.const 24 z).mul ((hlin z).mul (hsin z))).congr ?_ ?_ <;> ring
theorem hW (z) : HP W z (-96 * Real.sin z.1) 0 := by
  refine ((HP.const 24 z).mul ((HP.const 4 z).add ((HP.const 4 z).mul (hcos z)))).congr ?_ ?_ <;> ring

noncomputable def G (e : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![e ^ 2 + P z * P z, P z * Q z; P z * Q z, e ^ 2 + Q z * Q z]
noncomputable def D (e : ℝ) (z : ℝ × ℝ) : ℝ := e ^ 2 + (P z * P z + Q z * Q z)

theorem D_pos {e : ℝ} (he : 0 < e) (z) : 0 < D e z := by
  unfold D; nlinarith [mul_self_nonneg (P z), mul_self_nonneg (Q z), pow_pos he 2]
theorem hD (e z) : HP (D e) z (2 * (P z * R z + Q z * S z)) (2 * (P z * S z + Q z * W z)) := by
  refine ((HP.const (e ^ 2) z).add (((hP z).mul (hP z)).add ((hQ z).mul (hQ z)))).congr ?_ ?_ <;> ring

theorem h00 (e z) : HP (fun w => G e w 0 0) z (2 * P z * R z) (2 * P z * S z) := by
  refine ((HP.const (e ^ 2) z).add ((hP z).mul (hP z))).congr ?_ ?_ <;> ring
theorem h01 (e z) : HP (fun w => G e w 0 1) z (P z * S z + Q z * R z) (P z * W z + Q z * S z) :=
  (hP z).mul (hQ z)
theorem h10 (e z) : HP (fun w => G e w 1 0) z (P z * S z + Q z * R z) (P z * W z + Q z * S z) :=
  (hP z).mul (hQ z)
theorem h11 (e z) : HP (fun w => G e w 1 1) z (2 * Q z * S z) (2 * Q z * W z) := by
  refine ((HP.const (e ^ 2) z).add ((hQ z).mul (hQ z))).congr ?_ ?_ <;> ring

theorem det_G (e z) : det2 (G e z) = e ^ 2 * D e z := by
  simp [det2, G, D]; ring

noncomputable def gr (k : Fin 2) (z : ℝ × ℝ) : ℝ := if k = 0 then P z else Q z
noncomputable def he (i j : Fin 2) (z : ℝ × ℝ) : ℝ :=
  if i = 0 then (if j = 0 then R z else S z) else (if j = 0 then S z else W z)

theorem chr {e : ℝ} (h : 0 < e) (z) (k i j : Fin 2) :
    christoffel (G e) z k i j = gr k z * he i j z / D e z := by
  have hD0 := (D_pos h z).ne'
  have e0 := h.ne'
  unfold christoffel
  rw [Fin.sum_univ_two]
  have hdet := det_G e z
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, inv2, hdet, Matrix.of_apply,
      (h00 e z).p0, (h00 e z).p1, (h01 e z).p0, (h01 e z).p1, (h10 e z).p0, (h10 e z).p1,
      (h11 e z).p0, (h11 e z).p1, gr, he, if_true, one_ne_zero, if_false] <;>
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    field_simp <;> ring

theorem hgr (k z) : HP (gr k) z (he k 0 z) (he k 1 z) := by
  fin_cases k
  · exact hP z
  · exact hQ z

theorem curv {e : ℝ} (h : 0 < e) (z) :
    gaussCurvature (G e) z = (R z * W z - S z ^ 2) / D e z ^ 2 := by
  have hD0 := (D_pos h z).ne'
  have e0 := h.ne'
  have A : ∀ l : Fin 2, riemann13 (G e) z l 1 0 1 =
      ((he l 0 z * W z + gr l z * (-96 * Real.sin z.1)) * D e z
        - gr l z * W z * (2 * (P z * R z + Q z * S z))) / D e z ^ 2
      - ((he l 1 z * S z + gr l z * (-96 * Real.sin z.1)) * D e z
        - gr l z * S z * (2 * (P z * S z + Q z * W z))) / D e z ^ 2
      + (gr l z * R z * (P z * W z) + gr l z * S z * (Q z * W z)
        - gr l z * S z * (P z * S z) - gr l z * W z * (Q z * S z)) / D e z ^ 2 := by
    intro l
    unfold riemann13
    simp only [chr h, Fin.sum_univ_two]
    have a1 := (((hgr l z).mul (hW z)).div (hD e z) hD0).p0
    have a2 := (((hgr l z).mul (hS z)).div (hD e z) hD0).p1
    have b1 : (fun w => gr l w * he 1 1 w / D e w) = (fun w => gr l w * W w / D e w) := rfl
    have b2 : (fun w => gr l w * he 1 0 w / D e w) = (fun w => gr l w * S w / D e w) := rfl
    rw [b1, b2, a1, a2]
    simp only [he, gr, if_true, one_ne_zero, if_false]
    field_simp
    ring
  unfold gaussCurvature
  rw [A, A, det_G]
  simp only [he, gr, if_true, one_ne_zero, if_false, G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  field_simp
  simp only [D]
  ring

theorem curv_ge {e : ℝ} (h : 0 < e) (θ t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    -1 ≤ gaussCurvature (G e) (θ, t) := by
  rw [curv h, le_div_iff₀ (by have := D_pos h (θ, t); positivity)]
  obtain ⟨t0, t1⟩ := ht
  have hs := Real.sin_sq_add_cos_sq θ
  have hx1 := Real.neg_one_le_cos θ
  have hx2 := Real.cos_le_one θ
  have hDD : 576 * ((1 + t - 2 * t ^ 2) ^ 2 * (1 - Real.cos θ ^ 2) + (4 * t - (1 - 4 * t) * Real.cos θ) ^ 2) ≤ D e (θ, t) := by
    have : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    rw [← this]; simp only [D, P, Q]; nlinarith [sq_nonneg e]
  have hdet : R (θ, t) * W (θ, t) - S (θ, t) ^ 2 =
      576 * ((1 + Real.cos θ) * (4 * (1 + t - 2 * t ^ 2) * Real.cos θ - (1 - 4 * t) ^ 2 * (1 - Real.cos θ))) := by
    have : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    simp only [R, S, W, mul_pow, this]; ring
  rw [hdet]
  have hD0 := D_pos h (θ, t)
  generalize D e (θ, t) = d at *
  generalize Real.cos θ = x at *
  by_cases hc : 0 ≤ 4 * (1 + t - 2 * t ^ 2) * x - (1 - 4 * t) ^ 2 * (1 - x)
  · have : 0 ≤ (1 + x) * (4 * (1 + t - 2 * t ^ 2) * x - (1 - 4 * t) ^ 2 * (1 - x)) :=
      mul_nonneg (by linarith) hc
    nlinarith [sq_nonneg d]
  · rw [not_le] at hc
    have hphi : 0 ≤ 1 + t - 2 * t ^ 2 := by
      have := mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ 1 + 2 * t)
      linarith
    have key : 1 / 4 ≤ (1 + t - 2 * t ^ 2) ^ 2 * (1 - x ^ 2) + (4 * t - (1 - 4 * t) * x) ^ 2 := by
      have hx : 0 ≤ 1 - x ^ 2 := by
        have := mul_nonneg (by linarith : 0 ≤ 1 - x) (by linarith : 0 ≤ 1 + x)
        linarith
      have hA := mul_nonneg (sq_nonneg (1 + t - 2 * t ^ 2)) hx
      by_cases ha : 1 / 4 ≤ t
      · have q : 1 ≤ 4 * t - (1 - 4 * t) * x := by
          have := mul_nonneg (by linarith : 0 ≤ 4 * t - 1) (by linarith : 0 ≤ 1 + x)
          linarith
        have := pow_le_pow_left₀ zero_le_one q 2
        linarith
      · rw [not_le] at ha
        have p1 : 1 ≤ 1 + t - 2 * t ^ 2 := by
          have := mul_nonneg t0 (by linarith : 0 ≤ 1 - 2 * t)
          linarith
        have p2 := pow_le_pow_left₀ zero_le_one p1 2
        by_cases hy : x ≤ - 1 / 2
        · have q : 1 / 2 ≤ 4 * t - (1 - 4 * t) * x := by
            have := mul_nonneg t0 (by linarith : 0 ≤ 1 + x)
            linarith
          have := pow_le_pow_left₀ (by norm_num) q 2
          linarith
        · rw [not_le] at hy
          have hx3 : x ≤ 1 / 5 := by
            by_contra hcon
            rw [not_le] at hcon
            have g1 := mul_nonneg (sub_nonneg.2 p1) (by linarith : 0 ≤ x)
            have g2 : (1 - 4 * t) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            have g3 := mul_nonneg (sub_nonneg.2 g2) (by linarith : 0 ≤ 1 - x)
            linarith
          have g4 := mul_le_mul_of_nonneg_right p2 hx
          have g5 := mul_nonneg (by linarith : 0 ≤ 1 / 2 - x) (by linarith : 0 ≤ 1 / 2 + x)
          have g6 := sq_nonneg (4 * t - (1 - 4 * t) * x)
          linarith
    have hd : 144 ≤ d := by linarith
    have low : -36 ≤ (1 + x) * (4 * (1 + t - 2 * t ^ 2) * x - (1 - 4 * t) ^ 2 * (1 - x)) := by
      have q0 := mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ 1 + 2 * t)
      have q1 : (1 - 4 * t) ^ 2 ≤ 9 := by linarith
      have q2 : -18 ≤ 4 * (1 + t - 2 * t ^ 2) * x - (1 - 4 * t) ^ 2 * (1 - x) := by
        have r1 : 4 * (1 + t - 2 * t ^ 2) + (1 - 4 * t) ^ 2 ≤ 9 := by linarith
        have r2 := mul_nonneg (by linarith [sq_nonneg (1 - 4 * t)] :
          0 ≤ 4 * (1 + t - 2 * t ^ 2) + (1 - 4 * t) ^ 2) (by linarith : 0 ≤ 1 + x)
        linarith
      have q3 := mul_nonneg (neg_nonneg.2 hc.le) (by linarith : 0 ≤ 1 - x)
      linarith
    have := pow_le_pow_left₀ (by norm_num) hd 2
    linarith

theorem bdry {e : ℝ} (h : 0 < e) (θ : ℝ) : christoffel (G e) (θ, 0) 1 0 0 ≤ 0 ∧
    0 ≤ christoffel (G e) (θ, 1) 1 0 0 := by
  rw [chr h, chr h]
  constructor
  · apply div_nonpos_of_nonpos_of_nonneg _ (D_pos h _).le
    simp [gr, he, Q, R]; nlinarith [mul_self_nonneg (Real.cos θ)]
  · apply div_nonneg _ (D_pos h _).le
    simp [gr, he, Q, R]; norm_num

theorem cdP : ContDiff ℝ ∞ P := by unfold P; fun_prop
theorem cdQ : ContDiff ℝ ∞ Q := by unfold Q; fun_prop
theorem cdF : ContDiff ℝ ∞ F := by unfold F; fun_prop

theorem isCyl {e : ℝ} (h : 0 < e) : IsCylinderMetric (G e) := by
  refine ⟨?_, ?_, ?_⟩
  · have := cdP
    have := cdQ
    intro i j
    fin_cases i <;> fin_cases j <;> simp [G] <;> fun_prop
  · intro θ t
    simp [G, P, Q]
  · intro θ t _
    have hs : (G e (θ, t)).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    refine ⟨hs, ?_⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    · intro x hx
      have : 0 < x 0 ^ 2 + x 1 ^ 2 := by
        by_contra hc
        apply hx
        have a : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have b : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        ext i; fin_cases i <;> simp [a, b]
      have e2 : 0 < e ^ 2 := by positivity
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [mul_pos e2 this, sq_nonneg (P (θ, t) * x 0 + Q (θ, t) * x 1)]

/-! lengths -/

noncomputable def sp (e : ℝ) (z v : ℝ × ℝ) : ℝ :=
  Real.sqrt (e ^ 2 * (v.1 ^ 2 + v.2 ^ 2) + (P z * v.1 + Q z * v.2) ^ 2)

theorem len_eq (e γ) : curveLength (G e) γ = ∫ s in (0:ℝ)..1, sp e (γ s) (deriv γ s) := by
  unfold curveLength sp
  congr 1
  ext s
  congr 1
  simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  ring

theorem sp_nonneg (e z v) : 0 ≤ sp e z v := Real.sqrt_nonneg _

theorem sp_cont (e) {γ : ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 γ) :
    Continuous (fun s => sp e (γ s) (deriv γ s)) := by
  have h1 := h.continuous
  have h2 : Continuous (deriv γ) := h.continuous_deriv le_rfl
  have h3 := cdP.continuous
  have h4 := cdQ.continuous
  unfold sp
  fun_prop

theorem len_nonneg (e γ) : 0 ≤ curveLength (G e) γ := by
  rw [len_eq]
  exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sp_nonneg _ _ _)

theorem sp_ge (e z v) : |P z * v.1 + Q z * v.2| ≤ sp e z v := by
  apply Real.abs_le_sqrt; nlinarith [mul_nonneg (sq_nonneg e) (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2))]
theorem sp_ge1 (e z v) : |e * v.1| ≤ sp e z v := by
  apply Real.abs_le_sqrt; nlinarith [sq_nonneg (e * v.2), sq_nonneg (P z * v.1 + Q z * v.2)]
theorem sp_ge2 (e z v) : |e * v.2| ≤ sp e z v := by
  apply Real.abs_le_sqrt; nlinarith [sq_nonneg (e * v.1), sq_nonneg (P z * v.1 + Q z * v.2)]
theorem sp_le {e} (h : 0 < e) (z v) : sp e z v ≤ e * (|v.1| + |v.2|) + |P z * v.1 + Q z * v.2| := by
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have a := abs_nonneg v.1
  have b := abs_nonneg v.2
  have c := abs_nonneg (P z * v.1 + Q z * v.2)
  rw [← sq_abs v.1, ← sq_abs v.2, ← sq_abs (P z * v.1 + Q z * v.2)]
  have : 0 ≤ e ^ 2 * (|v.1| * |v.2|) := by positivity
  have : 0 ≤ e * (|v.1| + |v.2|) * |P z * v.1 + Q z * v.2| := by positivity
  nlinarith

theorem sp_smul (e z) (v : ℝ × ℝ) {c : ℝ} (hc : 0 ≤ c) : sp e z (c • v) = sp e z v * c := by
  unfold sp
  have : e ^ 2 * ((c • v).1 ^ 2 + (c • v).2 ^ 2) + (P z * (c • v).1 + Q z * (c • v).2) ^ 2
    = (e ^ 2 * (v.1 ^ 2 + v.2 ^ 2) + (P z * v.1 + Q z * v.2) ^ 2) * c ^ 2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

theorem low {e : ℝ} {γ : ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 γ) {f f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (cf : Continuous f') (hb : ∀ s, |f' s| ≤ sp e (γ s) (deriv γ s)) :
    |f 1 - f 0| ≤ curveLength (G e) γ := by
  rw [len_eq, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) (cf.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  exact intervalIntegral.integral_mono_on zero_le_one (cf.abs.intervalIntegrable _ _)
    ((sp_cont e h).intervalIntegrable _ _) (fun s _ => hb s)

theorem hder {γ : ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 γ) (s) : HasDerivAt γ (deriv γ s) s :=
  (h.differentiable one_ne_zero s).hasDerivAt

theorem hderF {γ : ℝ → ℝ × ℝ} {s v} (h : HasDerivAt γ v s) :
    HasDerivAt (fun s => F (γ s)) (P (γ s) * v.1 + Q (γ s) * v.2) s := by
  have h1 : HasFDerivAt F _ (γ s) := hF (γ s)
  have := h1.comp_hasDerivAt s h
  exact this.congr_deriv (by simp)

theorem lowF {e : ℝ} {γ : ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 γ) :
    |F (γ 1) - F (γ 0)| ≤ curveLength (G e) γ := by
  have h1 := h.continuous
  have h2 : Continuous (deriv γ) := h.continuous_deriv le_rfl
  have h3 := cdP.continuous
  have h4 := cdQ.continuous
  exact low h (f := fun s => F (γ s)) (fun s => hderF (hder h s)) (by fun_prop) (fun s => sp_ge _ _ _)
theorem low1 {e : ℝ} {γ : ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 γ) :
    |e * (γ 1).1 - e * (γ 0).1| ≤ curveLength (G e) γ := by
  have h2 : Continuous (deriv γ) := h.continuous_deriv le_rfl
  exact low h (f := fun s => e * (γ s).1) (f' := fun s => e * (deriv γ s).1)
    (fun s => ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s (hder h s)).const_mul e)
    (by fun_prop) (fun s => sp_ge1 _ _ _)
theorem low2 {e : ℝ} {γ : ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 γ) :
    |e * (γ 1).2 - e * (γ 0).2| ≤ curveLength (G e) γ := by
  have h2 : Continuous (deriv γ) := h.continuous_deriv le_rfl
  exact low h (f := fun s => e * (γ s).2) (f' := fun s => e * (deriv γ s).2)
    (fun s => ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s (hder h s)).const_mul e)
    (by fun_prop) (fun s => sp_ge2 _ _ _)

/-! distance -/

def Adm (p q : Cyl) (γ : ℝ → ℝ × ℝ) : Prop := ContDiff ℝ 1 γ ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).2 ∈ Set.Icc (0 : ℝ) 1) ∧
    proj (γ 0) = (p.1, p.2.1) ∧ proj (γ 1) = (q.1, q.2.1)

noncomputable def d (e : ℝ) (p q : Cyl) : ℝ := riemannianDist (G e) p q

theorem d_le {e p q γ} (h : Adm p q γ) : d e p q ≤ curveLength (G e) γ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨γ, _, _, _, _, rfl⟩
    exact len_nonneg _ _
  · exact ⟨γ, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩

noncomputable def c (x : ℝ × ℝ) : Cyl := ((x.1 : AddCircle (2 * Real.pi)), Set.projIcc 0 1 zero_le_one x.2)

theorem c2 {x : ℝ × ℝ} (h : x.2 ∈ Set.Icc (0:ℝ) 1) : ((c x).2 : ℝ) = x.2 := by
  simp only [c, Set.projIcc_of_mem zero_le_one h]

theorem lift (p : Cyl) : ∃ x : ℝ × ℝ, x.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ x.2 ∈ Set.Icc (0:ℝ) 1 ∧ c x = p := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h : p.1 ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [AddCircle.coe_image_Icc_eq]; trivial
  obtain ⟨a, ha, hp⟩ := h
  refine ⟨(a, p.2.1), ⟨ha.1, by linarith [ha.2]⟩, p.2.2, ?_⟩
  apply Prod.ext
  · exact hp
  · exact Set.projIcc_of_mem zero_le_one p.2.2

theorem phi_lip {t t' : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) (h' : t' ∈ Set.Icc (0:ℝ) 1) :
    |(1 + t - 2 * t ^ 2) - (1 + t' - 2 * t' ^ 2)| ≤ 3 * |t - t'| := by
  have : (1 + t - 2 * t ^ 2) - (1 + t' - 2 * t' ^ 2) = (1 - 2 * (t + t')) * (t - t') := by ring
  rw [this, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith [h.1, h.2, h'.1, h'.2]

theorem cos_lip (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have := Real.abs_cos_sub_cos_le a b
  exact this
theorem sin_lip (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have := Real.abs_sin_sub_sin_le a b
  exact this

theorem P_lip {x y : ℝ × ℝ} (h : x.2 ∈ Set.Icc (0:ℝ) 1) (h' : y.2 ∈ Set.Icc (0:ℝ) 1) :
    |P x - P y| ≤ 200 * (|x.1 - y.1| + |x.2 - y.2|) := by
  have e1 : P x - P y = 24 * ((1 + x.2 - 2 * x.2 ^ 2) * (Real.sin x.1 - Real.sin y.1)
    + ((1 + x.2 - 2 * x.2 ^ 2) - (1 + y.2 - 2 * y.2 ^ 2)) * Real.sin y.1) := by
    simp only [P]; ring
  have b1 : |1 + x.2 - 2 * x.2 ^ 2| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [h.1, h.2]
  have b2 := mul_le_mul b1 (sin_lip x.1 y.1) (abs_nonneg _) (by norm_num)
  have b3 := mul_le_mul (phi_lip h h') (Real.abs_sin_le_one y.1) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at b2 b3
  have b4 := abs_add_le ((1 + x.2 - 2 * x.2 ^ 2) * (Real.sin x.1 - Real.sin y.1)) (((1 + x.2 - 2 * x.2 ^ 2) - (1 + y.2 - 2 * y.2 ^ 2)) * Real.sin y.1)
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 24)]
  linarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2 - y.2)]

theorem Q_lip {x y : ℝ × ℝ} (h : x.2 ∈ Set.Icc (0:ℝ) 1) :
    |Q x - Q y| ≤ 200 * (|x.1 - y.1| + |x.2 - y.2|) := by
  have e1 : Q x - Q y = 24 * ((4 * x.2 - 1) * (Real.cos x.1 - Real.cos y.1)
    + (4 * (1 + Real.cos y.1)) * (x.2 - y.2)) := by
    simp only [Q]; ring
  have b1 : |4 * x.2 - 1| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have b0 : |4 * (1 + Real.cos y.1)| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos y.1, Real.cos_le_one y.1]
  have b2 := mul_le_mul b1 (cos_lip x.1 y.1) (abs_nonneg _) (by norm_num)
  have b3 := mul_le_mul_of_nonneg_right b0 (abs_nonneg (x.2 - y.2))
  rw [← abs_mul] at b2 b3
  have b4 := abs_add_le ((4 * x.2 - 1) * (Real.cos x.1 - Real.cos y.1)) ((4 * (1 + Real.cos y.1)) * (x.2 - y.2))
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 24)]
  linarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2 - y.2)]

noncomputable def N (x y : ℝ × ℝ) : ℝ := |y.1 - x.1| + |y.2 - x.2|
theorem N_nonneg (x y) : 0 ≤ N x y := by unfold N; positivity

noncomputable def seg (x y : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2))

theorem seg_adm {x y : ℝ × ℝ} (h : x.2 ∈ Set.Icc (0:ℝ) 1) (h' : y.2 ∈ Set.Icc (0:ℝ) 1) :
    Adm (c x) (c y) (seg x y) := by
  refine ⟨by unfold seg; fun_prop, ?_, ?_, ?_⟩
  · rintro s ⟨s0, s1⟩
    simp only [seg]
    constructor <;> nlinarith [h.1, h.2, h'.1, h'.2]
  · rw [c2 h]; simp [proj, seg, c]
  · rw [c2 h']; simp [proj, seg, c]

theorem seg_der (x y s) : HasDerivAt (seg x y) (y.1 - x.1, y.2 - x.2) s := by
  have a : ∀ u v : ℝ, HasDerivAt (fun s => u + s * v) v s := fun u v => by
    simpa using ((hasDerivAt_id s).mul_const v).const_add u
  exact (a _ _).prodMk (a _ _)

theorem d_seg {e : ℝ} (he : 0 < e) {x y : ℝ × ℝ} (h : x.2 ∈ Set.Icc (0:ℝ) 1) (h' : y.2 ∈ Set.Icc (0:ℝ) 1) :
    d e (c x) (c y) ≤ e * N x y + |F y - F x| + 200 * N x y ^ 2 := by
  have adm := seg_adm h h'
  refine (d_le adm).trans ?_
  rw [len_eq]
  obtain ⟨ξ, hξ, hξ2⟩ := exists_hasDerivAt_eq_slope (fun s => F (seg x y s)) _ zero_lt_one
    (by have := cdF.continuous; have := adm.1.continuous; fun_prop)
    (fun s _ => hderF (seg_der x y s))
  have hs0 : seg x y 0 = x := by simp [seg]
  have hs1 : seg x y 1 = y := by simp [seg]
  simp only [hs0, hs1, sub_zero, div_one] at hξ2
  have key : ∀ s ∈ Set.Icc (0:ℝ) 1, sp e (seg x y s) (deriv (seg x y) s) ≤ e * N x y + |F y - F x| + 200 * N x y ^ 2 := by
    intro s hs
    rw [(seg_der x y s).deriv]
    refine (sp_le he _ _).trans ?_
    have hx := Set.Ioo_subset_Icc_self hξ
    have hN : |(seg x y s).1 - (seg x y ξ).1| + |(seg x y s).2 - (seg x y ξ).2| ≤ N x y := by
      have a : |s - ξ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hx.1, hx.2]
      have b1 : (seg x y s).1 - (seg x y ξ).1 = (s - ξ) * (y.1 - x.1) := by simp only [seg]; ring
      have b2 : (seg x y s).2 - (seg x y ξ).2 = (s - ξ) * (y.2 - x.2) := by simp only [seg]; ring
      rw [b1, b2, abs_mul, abs_mul]
      unfold N
      nlinarith [abs_nonneg (y.1 - x.1), abs_nonneg (y.2 - x.2)]
    have p := (P_lip (adm.2.1 s hs) (adm.2.1 ξ hx)).trans (mul_le_mul_of_nonneg_left hN (by norm_num))
    have q := (Q_lip (y := seg x y ξ) (adm.2.1 s hs)).trans (mul_le_mul_of_nonneg_left hN (by norm_num))
    have p' := mul_le_mul_of_nonneg_right p (abs_nonneg (y.1 - x.1))
    have q' := mul_le_mul_of_nonneg_right q (abs_nonneg (y.2 - x.2))
    rw [← abs_mul] at p' q'
    have e1 : P (seg x y s) * (y.1 - x.1) + Q (seg x y s) * (y.2 - x.2) = (F y - F x) +
      ((P (seg x y s) - P (seg x y ξ)) * (y.1 - x.1) + (Q (seg x y s) - Q (seg x y ξ)) * (y.2 - x.2)) := by
      rw [← hξ2]; ring
    have a1 := abs_add_le (F y - F x) ((P (seg x y s) - P (seg x y ξ)) * (y.1 - x.1) + (Q (seg x y s) - Q (seg x y ξ)) * (y.2 - x.2))
    have a2 := abs_add_le ((P (seg x y s) - P (seg x y ξ)) * (y.1 - x.1)) ((Q (seg x y s) - Q (seg x y ξ)) * (y.2 - x.2))
    have a3 : 200 * N x y ^ 2 = 200 * N x y * |y.1 - x.1| + 200 * N x y * |y.2 - x.2| := by
      simp only [N]; ring
    show e * N x y + |P (seg x y s) * (y.1 - x.1) + Q (seg x y s) * (y.2 - x.2)| ≤ _
    rw [e1]
    linarith
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one ((sp_cont e adm.1).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) key
  simpa using this

theorem ex_adm (p q : Cyl) : ∃ γ, Adm p q γ := by
  obtain ⟨x, _, hx, rfl⟩ := lift p
  obtain ⟨y, _, hy, rfl⟩ := lift q
  exact ⟨_, seg_adm hx hy⟩

theorem le_d {e B p q} (h : ∀ γ, Adm p q γ → B ≤ curveLength (G e) γ) : B ≤ d e p q := by
  apply le_csInf
  · obtain ⟨γ, h⟩ := ex_adm p q
    exact ⟨_, γ, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩
  · rintro _ ⟨γ, h1, h2, h3, h4, rfl⟩
    exact h γ ⟨h1, h2, h3, h4⟩

theorem d_nonneg (e p q) : 0 ≤ d e p q := le_d (fun _ _ => len_nonneg _ _)

theorem d_self {e} (he : 0 < e) (p) : d e p p = 0 := by
  apply le_antisymm _ (d_nonneg _ _ _)
  obtain ⟨x, _, hx, rfl⟩ := lift p
  have := d_seg he hx hx
  simpa [N] using this

theorem d_comm_le (e p q) : d e p q ≤ d e q p := by
  apply le_d
  intro γ h
  have h1 : Adm p q (fun s => γ (1 - s)) := by
    refine ⟨h.1.comp (by fun_prop), ?_, ?_, ?_⟩
    · intro s hs
      exact h.2.1 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · simpa using h.2.2.2
    · simpa using h.2.2.1
  refine (d_le h1).trans (le_of_eq ?_)
  rw [len_eq, len_eq]
  have : ∀ s, sp e (γ (1 - s)) (deriv (fun s => γ (1 - s)) s) = sp e (γ (1 - s)) (deriv γ (1 - s)) := by
    intro s
    rw [deriv_comp_const_sub]
    unfold sp
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg]; ring
  simp only [this]
  rw [intervalIntegral.integral_comp_sub_left (fun s => sp e (γ s) (deriv γ s)) 1]
  simp

theorem d_comm (e p q) : d e p q = d e q p := le_antisymm (d_comm_le _ _ _) (d_comm_le _ _ _)

noncomputable def β : ℝ → ℝ := Real.smoothTransition
theorem βcd : ContDiff ℝ 1 β := Real.smoothTransition.contDiff
theorem βd (x) : HasDerivAt β (deriv β x) x := (βcd.differentiable one_ne_zero x).hasDerivAt
theorem βn (x) : 0 ≤ deriv β x := Real.smoothTransition.monotone.deriv_nonneg
theorem β0 {x : ℝ} (h : x ≤ 0) : β x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem β1 {x : ℝ} (h : 1 ≤ x) : β x = 1 := Real.smoothTransition.one_of_one_le h
theorem β0' {x : ℝ} (h : x ≤ 0) : deriv β x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro y; rw [β0 h]; exact Real.smoothTransition.nonneg y
theorem β1' {x : ℝ} (h : 1 ≤ x) : deriv β x = 0 := by
  apply IsLocalMax.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro y; rw [β1 h]; exact Real.smoothTransition.le_one y

theorem sp_shift (e : ℝ) (z w v : ℝ × ℝ) (k : ℤ) (h1 : w.1 = z.1 + k * (2 * Real.pi)) (h2 : w.2 = z.2) :
    sp e w v = sp e z v := by
  have a : Real.sin w.1 = Real.sin z.1 := by rw [h1]; exact Real.sin_add_int_mul_two_pi _ _
  have b : Real.cos w.1 = Real.cos z.1 := by rw [h1]; exact Real.cos_add_int_mul_two_pi _ _
  simp only [sp, P, Q, a, b, h2]

theorem coe_eq {a b : ℝ} (h : (a : AddCircle (2 * Real.pi)) = b) : ∃ k : ℤ, a = b + k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub (ψ := b) (θ := a)).1 h
  exact ⟨k, by linarith⟩

theorem concat {e p q r γ δ} (h : Adm p q γ) (k : Adm q r δ) :
    d e p r ≤ curveLength (G e) γ + curveLength (G e) δ := by
  have hq : proj (γ 1) = proj (δ 0) := h.2.2.2.trans k.2.2.1.symm
  have hq1 : (((γ 1).1 : ℝ) : AddCircle (2 * Real.pi)) = ((δ 0).1 : ℝ) := congrArg Prod.fst hq
  have hq2 : (γ 1).2 = (δ 0).2 := by
    have := congrArg Prod.snd hq
    exact this
  obtain ⟨n, hn⟩ := coe_eq hq1
  set η : ℝ → ℝ × ℝ := fun s => γ (β (2 * s)) + δ (β (2 * s - 1)) - δ 0 with hη
  have e1 : ∀ s, s ≤ 1 / 2 → η s = γ (β (2 * s)) := by
    intro s hs; simp only [hη, β0 (by linarith : 2 * s - 1 ≤ 0)]; simp
  have e2 : ∀ s, 1 / 2 ≤ s → η s = γ 1 + δ (β (2 * s - 1)) - δ 0 := by
    intro s hs; simp only [hη, β1 (by linarith : 1 ≤ 2 * s)]
  have βI : ∀ x, β x ∈ Set.Icc (0:ℝ) 1 := fun x => ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have cη : ContDiff ℝ 1 η := by
    have := h.1; have := k.1; have := βcd
    fun_prop
  have adm : Adm p r η := by
    refine ⟨cη, ?_, ?_, ?_⟩
    · intro s _
      rcases le_total s (1/2) with hs | hs
      · rw [e1 s hs]; exact h.2.1 _ (βI _)
      · rw [e2 s hs]
        simp only [Prod.snd_sub, Prod.snd_add, hq2, add_sub_cancel_left]; exact k.2.1 _ (βI _)
    · rw [e1 0 (by norm_num), β0 (by norm_num)]; exact h.2.2.1
    · rw [e2 1 (by norm_num), β1 (by norm_num), ← k.2.2.2]
      apply Prod.ext
      · simp only [proj, Prod.fst_sub, Prod.fst_add, AddCircle.coe_sub, AddCircle.coe_add, hq1, add_sub_cancel_left]
      · simp only [proj, Prod.snd_sub, Prod.snd_add, hq2, add_sub_cancel_left]
  refine (d_le adm).trans (le_of_eq ?_)
  have i1 : ∀ s, HasDerivAt (fun s => β (2 * s)) (2 * deriv β (2 * s)) s := by
    intro s
    have := (βd (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
    simpa [mul_comm, Function.comp_def] using this
  have i2 : ∀ s, HasDerivAt (fun s => β (2 * s - 1)) (2 * deriv β (2 * s - 1)) s := by
    intro s
    have := (βd (2 * s - 1)).comp s (((hasDerivAt_id s).const_mul 2).sub_const 1)
    simpa [mul_comm, Function.comp_def] using this
  have dη : ∀ s, deriv η s = (2 * deriv β (2 * s)) • deriv γ (β (2 * s)) + (2 * deriv β (2 * s - 1)) • deriv δ (β (2 * s - 1)) := by
    intro s
    exact ((((hder h.1 _).scomp s (i1 s)).add ((hder k.1 _).scomp s (i2 s))).sub_const (δ 0)).deriv
  have cβ : Continuous (deriv β) := βcd.continuous_deriv le_rfl
  rw [len_eq, len_eq, len_eq, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    ((sp_cont e cη).intervalIntegrable _ _) ((sp_cont e cη).intervalIntegrable _ _)]
  congr 1
  · have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1 / 2) (fun s _ => i1 s)
      (by fun_prop) (sp_cont e h.1)
    rw [β0 (by norm_num), β1 (by norm_num)] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    simp only [Function.comp]
    rw [dη, e1 s hs.2, β0' (by linarith [hs.2] : 2 * s - 1 ≤ 0)]
    simp only [mul_zero, zero_smul, add_zero]
    exact sp_smul _ _ _ (mul_nonneg zero_le_two (βn _))
  · have := intervalIntegral.integral_comp_mul_deriv (a := 1 / 2) (b := 1) (fun s _ => i2 s)
      (by fun_prop) (sp_cont e k.1)
    rw [β0 (by norm_num), β1 (by norm_num)] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    simp only [Function.comp]
    rw [dη, e2 s hs.1, β1' (by linarith [hs.1] : 1 ≤ 2 * s)]
    simp only [mul_zero, zero_smul, zero_add]
    rw [← sp_smul _ _ _ (mul_nonneg zero_le_two (βn _))]
    apply sp_shift _ _ _ _ n
    · simp only [Prod.fst_sub, Prod.fst_add, hn]; ring
    · simp only [Prod.snd_sub, Prod.snd_add, hq2]; ring

theorem d_tri (e p q r) : d e p r ≤ d e p q + d e q r := by
  have h1 : ∀ δ, Adm q r δ → d e p r - curveLength (G e) δ ≤ d e p q := fun δ k =>
    le_d (fun γ h => by linarith [concat (e := e) h k])
  have : d e p r - d e p q ≤ d e q r := le_d (fun δ k => by linarith [h1 δ k])
  linarith

noncomputable def Fc (p : Cyl) : ℝ :=
  24 * (2 * (p.2 : ℝ) ^ 2 - (1 + (p.2 : ℝ) - 2 * (p.2 : ℝ) ^ 2) * Real.Angle.cos (p.1 : Real.Angle))

theorem Fc_proj {p : Cyl} {z : ℝ × ℝ} (h : proj z = (p.1, p.2.1)) : F z = Fc p := by
  have h1 : ((z.1 : ℝ) : AddCircle (2 * Real.pi)) = p.1 := congrArg Prod.fst h
  have h2 : z.2 = p.2.1 := congrArg Prod.snd h
  unfold F Fc
  rw [← h1, h2]
  rfl

theorem Fc_c {x : ℝ × ℝ} (h : x.2 ∈ Set.Icc (0:ℝ) 1) : Fc (c x) = F x := by
  symm; apply Fc_proj; rw [c2 h]; rfl

theorem d_ge (e p q) : |Fc p - Fc q| ≤ d e p q := by
  apply le_d
  intro γ h
  rw [← Fc_proj h.2.2.1, ← Fc_proj h.2.2.2, abs_sub_comm]
  exact lowF h.1

theorem d_pos {e} (he : 0 < e) {p q} (h : d e p q = 0) : p = q := by
  have h2 : e * |(p.2 : ℝ) - q.2| ≤ d e p q := by
    apply le_d
    intro γ k
    have a : (γ 0).2 = p.2.1 := congrArg Prod.snd k.2.2.1
    have b : (γ 1).2 = q.2.1 := congrArg Prod.snd k.2.2.2
    have := low2 (e := e) k.1
    rwa [a, b, ← mul_sub, abs_mul, abs_of_pos he, abs_sub_comm] at this
  have h1 : e * ‖p.1 - q.1‖ ≤ d e p q := by
    apply le_d
    intro γ k
    have a : (((γ 0).1 : ℝ) : AddCircle (2 * Real.pi)) = p.1 := congrArg Prod.fst k.2.2.1
    have b : (((γ 1).1 : ℝ) : AddCircle (2 * Real.pi)) = q.1 := congrArg Prod.fst k.2.2.2
    have := low1 (e := e) k.1
    rw [← mul_sub, abs_mul, abs_of_pos he, abs_sub_comm] at this
    refine le_trans (mul_le_mul_of_nonneg_left ?_ he.le) this
    rw [← a, ← b, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  rw [h] at h1 h2
  apply Prod.ext
  · rw [← sub_eq_zero, ← norm_le_zero_iff]
    by_contra hc
    rw [not_le] at hc
    linarith [mul_pos he hc]
  · apply Subtype.ext
    rw [← sub_eq_zero, ← abs_nonpos_iff]
    by_contra hc
    rw [not_le] at hc
    linarith [mul_pos he hc]

noncomputable def M {e : ℝ} (he : 0 < e) : MetricSpace Cyl where
  dist := d e
  dist_self := d_self he
  dist_comm := d_comm e
  dist_triangle := d_tri e
  eq_of_dist_eq_zero := d_pos he

theorem M_compact {e : ℝ} (he : 0 < e) :
    @CompactSpace Cyl (M he).toUniformSpace.toTopologicalSpace := by
  have hK : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hc : @ContinuousOn _ Cyl _ (M he).toUniformSpace.toTopologicalSpace c
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (0:ℝ) 1) := by
    intro x hx
    refine (@tendsto_iff_dist_tendsto_zero Cyl _ (M he).toPseudoMetricSpace _ _ _).2 ?_
    have hb : Tendsto (fun y => e * N y x + |F x - F y| + 200 * N y x ^ 2)
        (𝓝[Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (0:ℝ) 1] x) (𝓝 0) := by
      have cc : Continuous (fun y => e * N y x + |F x - F y| + 200 * N y x ^ 2) := by
        have := cdF.continuous
        unfold N; fun_prop
      have := (cc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (0:ℝ) 1))
      simpa [N] using this
    refine squeeze_zero' (Filter.Eventually.of_forall (fun y => d_nonneg e _ _)) ?_ hb
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact d_seg he hy.2 hx.2
  have h2 := @IsCompact.image_of_continuousOn _ _ _ (M he).toUniformSpace.toTopologicalSpace _ _ hK hc
  refine @CompactSpace.mk _ (M he).toUniformSpace.toTopologicalSpace ?_
  convert h2
  symm
  rw [Set.eq_univ_iff_forall]
  intro p
  obtain ⟨x, h1, h2, h3⟩ := lift p
  exact ⟨x, ⟨h1, h2⟩, h3⟩

/-! path estimate -/

theorem path {e : ℝ} (he : 0 < e) (T : ℝ → ℝ × ℝ) (V U : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hT : ∀ s ∈ Set.Icc a b, (T s).2 ∈ Set.Icc (0:ℝ) 1)
    (hV : ∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b, s ≤ s' → N (T s) (T s') ≤ V s' - V s)
    (hU : ∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b, s ≤ s' → |F (T s') - F (T s)| ≤ U s' - U s)
    (cV : ContinuousOn V (Set.Icc a b)) :
    d e (c (T a)) (c (T b)) ≤ e * (V b - V a) + (U b - U a) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have key : ∀ κ > 0, d e (c (T a)) (c (T b)) ≤ (e + 200 * κ) * (V b - V a) + (U b - U a) := by
    intro κ hκ
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous cV) κ hκ
    have ind : ∀ n : ℕ, ∀ s ∈ Set.Icc a b, s ≤ a + n * (δ / 2) →
        d e (c (T a)) (c (T s)) ≤ (e + 200 * κ) * (V s - V a) + (U s - U a) := by
      intro n
      induction n with
      | zero =>
        intro s hs h
        have : s = a := le_antisymm (by simpa using h) hs.1
        subst this
        rw [d_self he]; simp
      | succ n ih =>
        intro s hs h
        push_cast at h
        have hs' : max a (s - δ / 2) ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hs.2])⟩
        have hle : max a (s - δ / 2) ≤ s := max_le hs.1 (by linarith)
        have h1 := ih _ hs' (max_le (by have : (0:ℝ) ≤ n * (δ / 2) := by positivity
                                        linarith) (by linarith))
        have hge : s - δ / 2 ≤ max a (s - δ / 2) := le_max_right _ _
        generalize max a (s - δ / 2) = r at *
        have h2 := d_seg he (hT r hs') (hT s hs)
        have h3 := hV r hs' s hs hle
        have h4 := hU r hs' s hs hle
        have h5 := hu s hs r hs' (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
        rw [Real.dist_eq] at h5
        have h6 := (le_abs_self _).trans h5.le
        have h7 := N_nonneg (T r) (T s)
        have h8 := d_tri e (c (T a)) (c (T r)) (c (T s))
        have h9 : N (T r) (T s) ^ 2 ≤ κ * (V s - V r) := by nlinarith
        have h10 := mul_le_mul_of_nonneg_left h3 he.le
        nlinarith
    obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (δ / 2))
    rw [div_le_iff₀ (by positivity)] at hn
    exact ind n b hb (by linarith)
  have hv : 0 ≤ V b - V a := (N_nonneg _ _).trans (hV a ha b hb hab)
  apply le_of_forall_pos_le_add
  intro η hη
  have := key (η / (200 * (V b - V a) + 1)) (by positivity)
  have h2 : 200 * (η / (200 * (V b - V a) + 1)) * (V b - V a) ≤ η := by
    have : 200 * (η / (200 * (V b - V a) + 1)) * (V b - V a) = η * ((200 * (V b - V a)) / (200 * (V b - V a) + 1)) := by ring
    rw [this]
    have : (200 * (V b - V a)) / (200 * (V b - V a) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  nlinarith

theorem axis {e : ℝ} (he : 0 < e) {a b : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    d e (c (0, a)) (c (0, b)) ≤ e + |F (0, a) - F (0, b)| := by
  have := path he (fun s => (0, s)) (fun s => s) (fun s => F (0, s)) hab
    (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun s _ s' _ h => by simp [N, abs_of_nonneg (sub_nonneg.2 h)])
    (fun s hs s' hs' h => by
      apply le_of_eq
      apply abs_of_nonneg
      simp only [F, Real.cos_zero]
      nlinarith [hs.1, hs'.1, mul_nonneg (sub_nonneg.2 h) (by linarith [hs.1, hs'.1] : 0 ≤ 4 * (s + s') - 1)])
    continuousOn_id
  have h2 := neg_abs_le (F (0, a) - F (0, b))
  nlinarith

noncomputable def u (k s : ℝ) : ℝ := (2 * s ^ 2 - k) / (1 + s - 2 * s ^ 2)

theorem piece {e : ℝ} (he : 0 < e) (k σ : ℝ) (hσ : |σ| = 1) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (h1 : ∀ s ∈ Set.Icc a b, 4 * s ^ 2 - s - 1 ≤ k) (h2 : ∀ s ∈ Set.Icc a b, k ≤ 1 + s)
    (hm : (∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b, 0 ≤ (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k)) ∨
      (∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b, (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k) ≤ 0)) :
    d e (c (σ * Real.arccos (u k a), a)) (c (σ * Real.arccos (u k b), b)) ≤ e * (Real.pi + 1) := by
  have ph : ∀ s ∈ Set.Icc a b, 0 < 1 + s - 2 * s ^ 2 := by
    intro s hs; nlinarith [hs.1, hs.2, mul_pos (by linarith [hs.2] : 0 < 1 - s) (by linarith [hs.1] : 0 < 1 + 2 * s)]
  have cu : ContinuousOn (fun s => Real.arccos (u k s)) (Set.Icc a b) := by
    apply Real.continuous_arccos.comp_continuousOn
    unfold u
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs => (ph s hs).ne')
  have hF0 : ∀ s ∈ Set.Icc a b, F (σ * Real.arccos (u k s), s) = 24 * k := by
    intro s hs
    have p := ph s hs
    have c1 : Real.cos (σ * Real.arccos (u k s)) = u k s := by
      have : Real.cos (σ * Real.arccos (u k s)) = Real.cos (Real.arccos (u k s)) := by
        rcases (abs_eq zero_le_one).1 hσ with h | h <;> rw [h] <;> simp
      rw [this]
      apply Real.cos_arccos
      · unfold u; rw [le_div_iff₀ p]; linarith [h2 s hs]
      · unfold u; rw [div_le_one p]; linarith [h1 s hs]
    simp only [F]
    rw [c1]
    unfold u
    field_simp
    ring
  have udiff : ∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b, u k s' - u k s =
      (s' - s) * ((k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k)) / ((1 + s - 2 * s ^ 2) * (1 + s' - 2 * s' ^ 2)) := by
    intro s hs s' hs'
    have p := (ph s hs).ne'
    have p' := (ph s' hs').ne'
    unfold u
    rw [div_sub_div _ _ p' p, div_eq_div_iff (mul_ne_zero p' p) (mul_ne_zero p p')]
    ring
  have hN : ∀ s s', s ≤ s' → N (σ * Real.arccos (u k s), s) (σ * Real.arccos (u k s'), s') =
      |Real.arccos (u k s') - Real.arccos (u k s)| + (s' - s) := by
    intro s s' h
    simp only [N]
    rw [← mul_sub, abs_mul, hσ, one_mul, abs_of_nonneg (sub_nonneg.2 h)]
  have hT : ∀ s ∈ Set.Icc a b, s ∈ Set.Icc (0:ℝ) 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hU : ∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b, s ≤ s' →
      |F (σ * Real.arccos (u k s'), s') - F (σ * Real.arccos (u k s), s)| ≤ (0:ℝ) - 0 := by
    intro s hs s' hs' _
    rw [hF0 s hs, hF0 s' hs']; simp
  have r1 := Real.arccos_nonneg (u k a)
  have r2 := Real.arccos_nonneg (u k b)
  have r3 := Real.arccos_le_pi (u k a)
  have r4 := Real.arccos_le_pi (u k b)
  rcases hm with hm | hm
  · have := path he (fun s => (σ * Real.arccos (u k s), s)) (fun s => s - Real.arccos (u k s)) (fun _ => 0) hab hT
      (fun s hs s' hs' h => by
        have q : u k s ≤ u k s' := by
          rw [← sub_nonneg, udiff s hs s' hs']
          exact div_nonneg (mul_nonneg (sub_nonneg.2 h) (hm s hs s' hs')) (mul_pos (ph s hs) (ph s' hs')).le
        have := Real.antitone_arccos q
        simp only [hN s s' h]
        rw [abs_of_nonpos (sub_nonpos.2 this)]; linarith) hU (continuousOn_id.sub cu)
    refine this.trans ?_
    nlinarith
  · have := path he (fun s => (σ * Real.arccos (u k s), s)) (fun s => s + Real.arccos (u k s)) (fun _ => 0) hab hT
      (fun s hs s' hs' h => by
        have q : u k s' ≤ u k s := by
          rw [← sub_nonpos, udiff s hs s' hs']
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (hm s hs s' hs')) (mul_pos (ph s hs) (ph s' hs')).le
        have := Real.antitone_arccos q
        simp only [hN s s' h]
        rw [abs_of_nonneg (sub_nonneg.2 this)]; linarith) hU (continuousOn_id.add cu)
    refine this.trans ?_
    nlinarith

theorem level {e : ℝ} (he : 0 < e) (σ : ℝ) (hσ : |σ| = 1) {θ t : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : ∃ r ∈ Set.Icc (1 / 8 : ℝ) 1, F (0, r) = F (σ * θ, t) ∧
      d e (c (σ * θ, t)) (c (0, r)) ≤ 2 * (e * (Real.pi + 1)) := by
  have hpi := Real.pi_pos
  have hcs : Real.cos (σ * θ) = Real.cos θ := by
    rcases (abs_eq zero_le_one).1 hσ with h | h <;> rw [h] <;> simp
  rcases ht.2.eq_or_lt with h1 | h1
  · subst h1
    refine ⟨1, by norm_num, by simp [F]; norm_num, ?_⟩
    have := path he (fun s => (σ * θ * (1 - s), 1)) (fun s => θ * s) (fun _ => 0) zero_le_one
      (fun s _ => by norm_num)
      (fun s _ s' _ h => by
        have : σ * θ * (1 - s') - σ * θ * (1 - s) = σ * (θ * (s - s')) := by ring
        simp only [N, this, abs_mul, hσ, abs_of_nonneg hθ.1, abs_of_nonpos (sub_nonpos.2 h)]
        simp; linarith)
      (fun s _ s' _ _ => by simp [F]; norm_num) (by fun_prop)
    simp only [sub_zero, mul_one, sub_self, mul_zero, add_zero] at this
    refine this.trans ?_
    nlinarith [hθ.2, mul_le_mul_of_nonneg_left hθ.2 he.le, mul_pos he hpi]
  · have ht0 := ht.1
    have x1 := Real.neg_one_le_cos θ
    have x2 := Real.cos_le_one θ
    have hp : 0 < 1 + t - 2 * t ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 - t) (by linarith : 0 < 1 + 2 * t)]
    obtain ⟨k, hk⟩ : ∃ k, k = 2 * t ^ 2 - (1 + t - 2 * t ^ 2) * Real.cos θ := ⟨_, rfl⟩
    have k1 : k ≤ 1 + t := by nlinarith
    have k2 : 4 * t ^ 2 - t - 1 ≤ k := by nlinarith
    have hq : (8 * t - 1) ^ 2 ≤ 17 + 16 * k := by nlinarith
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (17 + 16 * k) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
    have r2 : r ^ 2 = 17 + 16 * k := by rw [hr]; exact Real.sq_sqrt (le_trans (sq_nonneg _) hq)
    have r3 := abs_le_of_sq_le_sq' (by rw [r2]; exact hq : (8 * t - 1) ^ 2 ≤ r ^ 2) r0
    have r7 : r < 7 := by nlinarith
    obtain ⟨b, hb⟩ : ∃ b, b = (1 + r) / 8 := ⟨_, rfl⟩
    have b1 : b < 1 := by linarith
    have tb : t ≤ b := by linarith [r3.2]
    have bk : 4 * b ^ 2 - b - 1 = k := by rw [hb]; nlinarith
    have b8 : 1 / 8 ≤ b := by linarith
    have hp' : 0 < 1 + b - 2 * b ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 - b) (by linarith : 0 < 1 + 2 * b)]
    have ut : Real.arccos (u k t) = θ := by
      have : u k t = Real.cos θ := by unfold u; rw [div_eq_iff hp.ne', hk]; ring
      rw [this, Real.arccos_cos hθ.1 hθ.2]
    have ub : Real.arccos (u k b) = 0 := by
      have : u k b = 1 := by unfold u; rw [div_eq_one_iff_eq hp'.ne']; linarith
      rw [this, Real.arccos_one]
    refine ⟨b, ⟨b8, b1.le⟩, ?_, ?_⟩
    · simp only [F, hcs, Real.cos_zero]; linarith
    have A1 : ∀ s ∈ Set.Icc t b, 4 * s ^ 2 - s - 1 ≤ k := by
      intro s hs
      have : (8 * s - 1) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hs.1, r3.1]) (by linarith [hs.2])
      nlinarith
    have A2 : ∀ s ∈ Set.Icc t b, k ≤ 1 + s := fun s hs => by linarith [hs.1]
    have main1 : ∀ s0 ∈ Set.Icc t b,
        ((∀ s ∈ Set.Icc t s0, ∀ s' ∈ Set.Icc t s0, 0 ≤ (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k)) ∨
        (∀ s ∈ Set.Icc t s0, ∀ s' ∈ Set.Icc t s0, (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k) ≤ 0)) →
        ((∀ s ∈ Set.Icc s0 b, ∀ s' ∈ Set.Icc s0 b, 0 ≤ (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k)) ∨
        (∀ s ∈ Set.Icc s0 b, ∀ s' ∈ Set.Icc s0 b, (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k) ≤ 0)) →
        d e (c (σ * θ, t)) (c (0, b)) ≤ 2 * (e * (Real.pi + 1)) := by
      intro s0 hs0 m1 m2
      have p1 := piece he k σ hσ ht0 hs0.1 (hs0.2.trans_lt b1) (fun s hs => A1 s ⟨hs.1, hs.2.trans hs0.2⟩)
        (fun s hs => A2 s ⟨hs.1, hs.2.trans hs0.2⟩) m1
      have p2 := piece he k σ hσ (ht0.trans hs0.1) hs0.2 b1 (fun s hs => A1 s ⟨hs0.1.trans hs.1, hs.2⟩)
        (fun s hs => A2 s ⟨hs0.1.trans hs.1, hs.2⟩) m2
      rw [ut] at p1
      rw [ub, mul_zero] at p2
      linarith [d_tri e (c (σ * θ, t)) (c (σ * Real.arccos (u k s0), s0)) (c (0, b))]
    have hbI : b ∈ Set.Icc t b := ⟨tb, le_rfl⟩
    have htI : t ∈ Set.Icc t b := ⟨le_rfl, tb⟩
    rcases le_total 0 (k - 2 * (k - 1) ^ 2) with hK | hK
    · have z : ∀ s ∈ Set.Icc t b, ∀ s' ∈ Set.Icc t b, 0 ≤ (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k) := by
        intro s hs s' hs'
        nlinarith [mul_nonneg (sub_nonneg.2 (A2 s hs)) (sub_nonneg.2 (A2 s' hs'))]
      exact main1 b hbI (Or.inl z) (Or.inl fun s hs s' hs' => z s ⟨tb.trans hs.1, hs.2⟩ s' ⟨tb.trans hs'.1, hs'.2⟩)
    · obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (-(k - 2 * (k - 1) ^ 2) / 2) := ⟨_, rfl⟩
      have w0 : 0 ≤ w := hw ▸ Real.sqrt_nonneg _
      have w2 : w * w = -(k - 2 * (k - 1) ^ 2) / 2 := by rw [hw]; exact Real.mul_self_sqrt (by linarith)
      have up : ∀ s s', w ≤ 1 + s - k → w ≤ 1 + s' - k → 0 ≤ (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k) := by
        intro s s' h h'
        have := mul_le_mul h h' w0 (w0.trans h)
        linarith
      have dn : ∀ s s', 0 ≤ 1 + s - k → 0 ≤ 1 + s' - k → 1 + s - k ≤ w → 1 + s' - k ≤ w → (k - 2 * (k - 1) ^ 2) + 2 * (1 + s - k) * (1 + s' - k) ≤ 0 := by
        intro s s' g g' h h'
        have := mul_le_mul h h' g' w0
        linarith
      rcases le_total (w + k - 1) t with c1 | c1
      · exact main1 t htI (Or.inl fun s hs s' hs' => up s s' (by linarith [hs.1]) (by linarith [hs'.1]))
          (Or.inl fun s hs s' hs' => up s s' (by linarith [hs.1]) (by linarith [hs'.1]))
      rcases le_total b (w + k - 1) with c2 | c2
      · exact main1 b hbI (Or.inr fun s hs s' hs' => dn s s' (by linarith [hs.1]) (by linarith [hs'.1]) (by linarith [hs.2]) (by linarith [hs'.2]))
          (Or.inr fun s hs s' hs' => dn s s' (by linarith [hs.1]) (by linarith [hs'.1]) (by linarith [hs.2]) (by linarith [hs'.2]))
      · exact main1 (w + k - 1) ⟨c1, c2⟩ (Or.inr fun s hs s' hs' => dn s s' (by linarith [hs.1]) (by linarith [hs'.1]) (by linarith [hs.2]) (by linarith [hs'.2]))
          (Or.inl fun s hs s' hs' => up s s' (by linarith [hs.1]) (by linarith [hs'.1]))

theorem toAxis {e : ℝ} (he : 0 < e) (p : Cyl) : ∃ r ∈ Set.Icc (1 / 8 : ℝ) 1, F (0, r) = Fc p ∧
      d e p (c (0, r)) ≤ 2 * (e * (Real.pi + 1)) := by
  obtain ⟨⟨θ, t⟩, h1, h2, rfl⟩ := lift p
  rw [Fc_c h2]
  rcases le_total 0 θ with h | h
  · simpa using level he 1 (by simp) ⟨h, h1.2⟩ h2
  · simpa using level he (-1) (by simp) (θ := -θ) ⟨by linarith, by linarith [h1.1]⟩ h2

theorem d_up {e : ℝ} (he : 0 < e) (p q : Cyl) : d e p q ≤ |Fc p - Fc q| + 20 * e := by
  obtain ⟨a, ha, fa, da⟩ := toAxis he p
  obtain ⟨b, hb, fb, db⟩ := toAxis he q
  have ax : d e (c (0, a)) (c (0, b)) ≤ e + |F (0, a) - F (0, b)| := by
    rcases le_total a b with h | h
    · exact axis he ha.1 h hb.2
    · rw [d_comm, abs_sub_comm]; exact axis he hb.1 h ha.2
  rw [fa, fb] at ax
  have t1 := d_tri e p (c (0, a)) q
  have t2 := d_tri e (c (0, a)) (c (0, b)) q
  rw [d_comm e (c (0, b)) q] at t2
  have := mul_lt_mul_of_pos_left Real.pi_lt_d2 he
  linarith

theorem Fc_mem (p : Cyl) : Fc p + 51 / 2 ∈ Set.Icc (0:ℝ) (147 / 2) := by
  obtain ⟨r, hr, h, _⟩ := toAxis one_pos p
  rw [← h]
  simp only [F, Real.cos_zero]
  constructor
  · nlinarith [sq_nonneg (8 * r - 1)]
  · nlinarith [hr.1, hr.2]

theorem Fc_surj (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (147 / 2)) : ∃ p, Fc p + 51 / 2 = y := by
  have r0 := Real.sqrt_nonneg (2 * y / 3)
  have r2 := Real.sq_sqrt (by linarith [hy.1] : 0 ≤ 2 * y / 3)
  generalize Real.sqrt (2 * y / 3) = r at *
  have r7 : r ≤ 7 := by nlinarith [hy.2]
  refine ⟨c (0, (1 + r) / 8), ?_⟩
  rw [Fc_c ⟨by simp only; linarith, by simp only; linarith⟩]
  simp only [F, Real.cos_zero]
  nlinarith

theorem gh {e : ℝ} (he : 0 < e) (i1 : Nonempty Cyl) (i2 : Nonempty (Set.Icc (0:ℝ) (147 / 2)))
    (i3 : CompactSpace (Set.Icc (0:ℝ) (147 / 2))) :
    @GromovHausdorff.ghDist Cyl (Set.Icc (0 : ℝ) (147 / 2)) (M he) i1 (M_compact he) inferInstance i2 i3 ≤ 10 * e := by
  have := @GromovHausdorff.ghDist_le_of_approx_subsets Cyl (M he) (M_compact he) i1
    (Set.Icc (0 : ℝ) (147 / 2)) inferInstance i3 i2 Set.univ (fun p => ⟨Fc p.1 + 51 / 2, Fc_mem p.1⟩) 0 (20 * e) 0
    (fun x => ⟨x, trivial, (d_self he x).le⟩)
    (fun y => by
      obtain ⟨p, hp⟩ := Fc_surj y.1 y.2
      refine ⟨⟨p, trivial⟩, le_of_eq ?_⟩
      rw [dist_eq_zero]
      exact Subtype.ext hp.symm)
    (fun x y => by
      show abs (d e x.1 y.1 - abs ((Fc x.1 + 51 / 2) - (Fc y.1 + 51 / 2))) ≤ _
      rw [add_sub_add_right_eq_sub, abs_le]
      constructor <;> linarith [d_ge e x.1 y.1, d_up he x.1 y.1])
  linarith

theorem blen (e : ℝ) : 24 * Real.pi ≤ boundaryLength (G e) := by
  unfold boundaryLength
  have h2 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (G e (θ, 1) 0 0) :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => Real.sqrt_nonneg _)
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), 24 * Real.sin θ ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (G e (θ, 0) 0 0) := by
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · apply Continuous.intervalIntegrable
      have := cdP.continuous
      simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val', Matrix.cons_val_fin_one]
      fun_prop
    · intro θ _
      apply Real.le_sqrt_of_sq_le
      simp only [G, P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val', Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg e, Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ), mul_nonneg (sq_nonneg (Real.sin θ)) (sub_nonneg.2 (Real.sin_sq_le_one θ))]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq] at h1
  simp at h1
  linarith

end X479897

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479897.main) := by
  intro H
  have hp : ∀ i : ℕ, (0:ℝ) < 1 / ((i : ℝ) + 1) := fun i => by positivity
  have := H (147 / 2) (by norm_num) (fun i => X479897.G (1 / ((i : ℝ) + 1))) (fun i => X479897.M (hp i))
    (fun i => X479897.isCyl (hp i)) (fun i p q => rfl) (fun i => X479897.M_compact (hp i))
    (fun i θ t ht => X479897.curv_ge (hp i) θ t ht) (fun i θ => X479897.bdry (hp i) θ)
    (by
      have lim : Filter.Tendsto (fun i : ℕ => 10 * (1 / ((i : ℝ) + 1))) Filter.atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 10
      refine squeeze_zero (fun i => ?_) (fun i => X479897.gh (hp i) _ _ _) lim
      unfold GromovHausdorff.ghDist
      exact dist_nonneg)
  have h2 := ge_of_tendsto' this (fun i => X479897.blen _)
  linarith [Real.pi_pos]
