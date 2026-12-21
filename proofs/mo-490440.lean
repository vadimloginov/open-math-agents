import OMAStatements.S_mo_490440
import Mathlib

-- Problem: mo-490440
-- Upstream: https://mathoverflow.net/questions/490440
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Matrix


namespace OMA.Aux490440
open OMA.S_mo_490440

lemma col {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] (M : Matrix ι ι R) (k : ι) :
    M *ᵥ Pi.single k 1 = fun i => M i k := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma symm_dot {ι R : Type*} [Fintype ι] [CommSemiring R] (M : Matrix ι ι R) (hM : Mᵀ = M)
    (v w : ι → R) : M *ᵥ v ⬝ᵥ w = v ⬝ᵥ M *ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hM]

lemma symE {n : ℕ} (D : SpecialKahlerData n) (x) (i j : Fin (2 * n)) : D.A x i j = D.A x j i := by
  have := congrFun (congrFun (D.A_symm_mat x) j) i
  simpa [Matrix.transpose_apply] using this

lemma tens {n : ℕ} (D : SpecialKahlerData n) (a b c : Fin (2 * n)) :
    D.A (Pi.single a 1) b c = D.A (Pi.single c 1) b a := by
  have h := congrFun (D.A_symm_arg (Pi.single a 1) (Pi.single c 1)) b
  simp only [col] at h
  exact h

lemma trace0 {n : ℕ} (D : SpecialKahlerData n) (x) : (D.A x).trace = 0 := by
  have h1 : D.I * D.A x * D.I = D.A x := by
    rw [mul_assoc, D.A_anti_I, mul_neg, ← mul_assoc, D.I_sq]; simp
  have h2 : (D.I * D.A x * D.I).trace = -(D.A x).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, D.I_sq, neg_mul, one_mul, Matrix.trace_neg]
  rw [h1] at h2; linarith

lemma harm {n : ℕ} (D : SpecialKahlerData n) :
    ∑ k : Fin (2 * n), (D.A (Pi.single k 1)).mulVec (Pi.single k 1) = 0 := by
  ext j
  simp only [Finset.sum_apply, col, Pi.zero_apply]
  have : ∀ k, D.A (Pi.single k 1) j k = D.A (Pi.single j 1) k k := by
    intro k; rw [symE D (Pi.single k 1) j k, tens D k k j]
  simp only [this]
  have := trace0 D (Pi.single j 1)
  simpa [Matrix.trace] using this

lemma ric {n : ℕ} (D : SpecialKahlerData n) (x) :
    skRic D x = ∑ k : Fin (2 * n), ∑ i : Fin (2 * n), (D.A x i k) ^ 2 := by
  have h1 : ∀ k : Fin (2 * n), (skCurv D (Pi.single k 1) x).mulVec x ⬝ᵥ Pi.single k 1
      = ∑ i, (D.A x i k) ^ 2 - ∑ l, D.A (Pi.single l 1) k k * (D.A x *ᵥ x) l := by
    intro k
    rw [dotProduct_single, mul_one, skCurv, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, D.A_symm_arg (Pi.single k 1) x, col]
    generalize D.A x *ᵥ x = w
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; rw [symE D x k i, sq]
    · apply Finset.sum_congr rfl; intro l _; rw [tens D k k l]
  have h2 : ∑ k : Fin (2 * n), ∑ l, D.A (Pi.single l 1) k k * (D.A x *ᵥ x) l = 0 := by
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro l _
    rw [← Finset.sum_mul]
    have := trace0 D (Pi.single l 1)
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this, zero_mul]
  unfold skRic
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, h2, sub_zero]

lemma AI {n : ℕ} (D : SpecialKahlerData n) (x) : D.A (D.I *ᵥ x) = -(D.I * D.A x) := by
  ext i k
  have h := congrFun (D.A_symm_arg (D.I *ᵥ x) (Pi.single k 1)) i
  simp only [col] at h
  rw [h, Matrix.mulVec_mulVec, D.A_anti_I, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    D.A_symm_arg (Pi.single k 1) x, col]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

lemma ricnn {n : ℕ} (D : SpecialKahlerData n) (x) : 0 ≤ skRic D x := by
  rw [ric]; positivity

lemma ric0 {n : ℕ} (D : SpecialKahlerData n) (x) : skRic D x = 0 ↔ D.A x = 0 := by
  rw [ric]
  constructor
  · intro h
    ext i k
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)] at h
    have h' := h k (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h'
    have h'' := h' i (Finset.mem_univ _)
    rw [Matrix.zero_apply]
    exact pow_eq_zero_iff two_ne_zero |>.mp h''
  · intro h; simp [h]

lemma part1 : Part1 := by
  intro n D
  have hA0 : (∀ x, D.A x = 0) ↔ ∀ j, D.A (Pi.single j 1) = 0 := ⟨fun h j => h _, fun h x => by
    have : D.A = 0 := (Pi.basisFun ℝ (Fin (2 * n))).ext (fun j => by simpa using h j)
    simp [this]⟩
  refine ⟨trace0 D, harm D, fun x y => ⟨?_, ?_⟩, ?_, fun x => ⟨ric D x, ricnn D x, ric0 D x⟩,
    ⟨Finset.sum_nonneg (fun j _ => ricnn D _), ?_, ?_⟩, fun x => ?_⟩
  · simp [skCurv, Matrix.transpose_sub, Matrix.transpose_mul, D.A_symm_mat]
  · have hx := D.A_anti_I x
    have hy := D.A_anti_I y
    have e1 : D.A y * (D.A x * D.I) = D.I * (D.A y * D.A x) := by
      rw [hx, mul_neg, ← mul_assoc, hy, neg_mul, neg_neg, mul_assoc]
    have e2 : D.A x * (D.A y * D.I) = D.I * (D.A x * D.A y) := by
      rw [hy, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]
    simp only [skCurv, sub_mul, mul_sub, mul_assoc, e1, e2]
  · intro x y z
    simp only [skCurv, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    rw [D.A_symm_arg x z, D.A_symm_arg y z, D.A_symm_arg y x]
    abel
  · unfold skScal
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ricnn D _), hA0]
    simp only [Finset.mem_univ, true_implies]
    exact forall_congr' (fun j => ric0 D _)
  · intro h x y; simp [skCurv, h]
  · have hP : D.A x * D.I = -(D.I * D.A x) := D.A_anti_I x
    have hP2 : ∀ X, D.A x * (D.I * X) = -(D.I * (D.A x * X)) := by
      intro X; rw [← mul_assoc, hP, neg_mul, mul_assoc]
    have hI2 : ∀ X, D.I * (D.I * X) = -X := by
      intro X; rw [← mul_assoc, D.I_sq, neg_mul, one_mul]
    have e3 : skCurv D x (D.I *ᵥ x) * D.I = D.A x * D.A x + D.A x * D.A x := by
      simp only [skCurv, AI, sub_mul, neg_mul, mul_neg, mul_assoc, hP, hP2, hI2, neg_neg]
      abel
    have e5 : (skCurv D x (D.I.mulVec x)).mulVec (D.I.mulVec x) ⬝ᵥ x =
        2 * ((D.A x).mulVec x ⬝ᵥ (D.A x).mulVec x) := by
      rw [Matrix.mulVec_mulVec, e3, Matrix.add_mulVec, add_dotProduct, ← Matrix.mulVec_mulVec,
        symm_dot _ (D.A_symm_mat x)]
      ring
    refine ⟨e5, ?_⟩
    rw [e5]
    have : 0 ≤ (D.A x).mulVec x ⬝ᵥ (D.A x).mulVec x :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith

lemma gre (n : ℕ) (v w : Fin n → ℂ) :
    (stdGamma n (v, w) (v, w)).re = -2 * ∑ j, (v j * star (w j)).im := by
  simp only [stdGamma, stdOmega, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Complex.re_sum, Complex.im_sum, Complex.sub_im]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

lemma qid (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᵀ = H) (v : Fin n → ℂ) :
    -∑ j, (v j * star ((H *ᵥ v) j)).im =
      (∑ i, ∑ j, (v i).re * (H i j).im * (v j).re) + ∑ i, ∑ j, (v i).im * (H i j).im * (v j).im := by
  have hs : ∀ i j, H j i = H i j := fun i j => by simpa using congrFun (congrFun hH i) j
  have hR : ∑ i, ∑ j, (H i j).re * ((v i).im * (v j).re - (v i).re * (v j).im) = 0 := by
    have : ∑ i, ∑ j, (H i j).re * ((v i).im * (v j).re) =
        ∑ i, ∑ j, (H i j).re * ((v i).re * (v j).im) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; rw [hs]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
  have key : -∑ j, (v j * star ((H *ᵥ v) j)).im = ∑ i, ∑ j, ((v i).re * (H i j).im * (v j).re +
      (v i).im * (H i j).im * (v j).im -
      (H i j).re * ((v i).im * (v j).re - (v i).re * (v j).im)) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
    simp only [Matrix.mulVec, dotProduct, star_sum, Finset.mul_sum, Complex.im_sum,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp [Complex.mul_im, Complex.mul_re]; ring
  rw [key]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hR, sub_zero]

lemma part2 : Part2 := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    apply Complex.ext <;>
      simp [stdGamma, stdOmega, Complex.mul_re, Complex.mul_im, Finset.sum_sub_distrib] <;>
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] <;>
      apply Finset.sum_congr rfl <;> intro x _ <;> ring
  · intro x hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have hpos : 0 < ∑ i, Complex.normSq (x i) :=
      Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hj⟩
    rw [gre, gre]
    have e1 : ∀ i, (x i * star ((Complex.I • x) i)).im = -Complex.normSq (x i) := by
      intro i; simp [Complex.mul_im, Complex.normSq_apply]
    have e2 : ∀ i, (x i * star (((-Complex.I) • x) i)).im = Complex.normSq (x i) := by
      intro i; simp [Complex.mul_im, Complex.normSq_apply]
    simp only [e1, e2, Finset.sum_neg_distrib]
    constructor <;> linarith
  · intro H
    constructor
    · intro h
      ext a b
      have h1 := h (Pi.single a 1) (Pi.single b 1)
      simp [stdOmega, Matrix.mulVec, dotProduct, Pi.single_apply] at h1
      simp only [Matrix.transpose_apply]
      linear_combination -h1
    · intro hH u v
      simp only [stdOmega]
      rw [Finset.sum_sub_distrib]
      change u ⬝ᵥ H *ᵥ v - H *ᵥ u ⬝ᵥ v = 0
      rw [symm_dot H hH, sub_self]
  · intro H hH
    constructor
    · intro h x hx
      have hv : (fun j => (x j : ℂ)) ≠ 0 := by
        intro h0; apply hx; funext j; have := congrFun h0 j; simpa using this
      have h1 := h _ hv
      rw [gre] at h1
      have q := qid n H hH (fun j => (x j : ℂ))
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero] at q
      linarith
    · intro h v hv
      have Qnn : ∀ y : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, y i * (H i j).im * y j := by
        intro y
        by_cases hy : y = 0
        · simp [hy]
        · exact le_of_lt (h y hy)
      rw [gre]
      have q := qid n H hH v
      by_cases ha : (fun j => (v j).re) = 0
      · have hb : (fun j => (v j).im) ≠ 0 := by
          intro hb; apply hv; funext j
          apply Complex.ext
          · simpa using congrFun ha j
          · simpa using congrFun hb j
        have := h _ hb
        have := Qnn (fun j => (v j).re)
        linarith
      · have := h _ ha
        have := Qnn (fun j => (v j).im)
        linarith

lemma liou {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ)
    (hf : Differentiable ℂ f) (hp : ∀ z, 0 < (f z).im) (z w : E) : f z = f w := by
  have hne : ∀ z, f z + Complex.I ≠ 0 := by
    intro z h; have := congrArg Complex.im h; simp at this; linarith [hp z]
  set g : E → ℂ := fun z => (f z - Complex.I) / (f z + Complex.I) with hg
  have hgd : Differentiable ℂ g := by
    intro z
    simp only [hg, div_eq_mul_inv]
    exact ((hf z).sub_const Complex.I).mul (((hf z).add_const Complex.I).inv (hne z))
  have hb : Bornology.IsBounded (Set.range g) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [hg, norm_div]
    rw [div_le_one (norm_pos_iff.mpr (hne z))]
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]; nlinarith [hp z]
  have := hgd.apply_eq_apply_of_bounded hb z w
  simp only [hg] at this
  rw [div_eq_div_iff (hne z) (hne w)] at this
  have h2 : (2 * Complex.I) * (f z - f w) = 0 := by linear_combination this
  rcases mul_eq_zero.mp h2 with h | h
  · simp at h
  · exact sub_eq_zero.mp h

lemma part3 : Part3 := by
  intro n _ H hd hs hp z₁ z₂
  have hsym : ∀ z i j, H z j i = H z i j := fun z i j => by
    simpa using congrFun (congrFun (hs z) i) j
  have diag : ∀ i z w, H z i i = H w i i := by
    intro i z w
    apply liou (fun z => H z i i) (hd i i) _ z w
    intro z
    have := hp z (Pi.single i 1) (fun h => by simpa using congrFun h i)
    simpa [Pi.single_apply] using this
  ext i j
  by_cases hij : i = j
  · subst hij; exact diag i z₁ z₂
  · have := liou (fun z => H z i i + H z j j + 2 * H z i j)
      (((hd i i).add (hd j j)).add ((hd i j).const_mul 2)) ?_ z₁ z₂
    · rw [diag i z₁ z₂, diag j z₁ z₂] at this
      have h2 : (2 : ℂ) * H z₁ i j = 2 * H z₂ i j := by linear_combination this
      exact mul_left_cancel₀ two_ne_zero h2
    · intro z
      have := hp z (Pi.single i 1 + Pi.single j 1) (fun h => by
        have := congrFun h i
        simp [Pi.single_apply, hij] at this)
      simp [Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, hij, Ne.symm hij,
        hsym z i j] at this
      simp [Complex.mul_im]
      linarith

lemma part4a : Part4a := by
  refine ⟨fun z => ⟨?_, ?_⟩, ⟨Complex.I, 2 * Complex.I, by simp, by simp, ?_⟩,
    fun y hy => ⟨?_, ?_, ?_, by positivity⟩, ?_⟩
  · exact ((hasDerivAt_pow 3 z).div_const 6).congr_deriv (by norm_num; ring)
  · exact ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by norm_num)
  · intro h; have := congrArg Complex.im h; norm_num at this
  · simpa [one_div] using Real.hasDerivAt_log hy.ne'
  · simpa [one_div] using hasDerivAt_inv hy.ne'
  · field_simp
  · intro a ha
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num)]
    norm_num; ring

lemma part4b : Part4b := by
  intro r hr0 hr1
  have hL : Real.log r < 0 := Real.log_neg hr0 hr1
  have hpi := Real.pi_pos
  have hg : 0 < logMetric r := by
    unfold logMetric; apply div_pos (by linarith) (by positivity)
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => -(Real.log t) / (2 * Real.pi)) (-(r⁻¹) / (2 * Real.pi)) r :=
      (Real.hasDerivAt_log hr0.ne').neg.div_const _
    have h2 := h1.log (by unfold logMetric at hg; exact hg.ne')
    show HasDerivAt (fun t => Real.log (-(Real.log t) / (2 * Real.pi))) _ r
    have hL0 := hL.ne
    exact h2.congr_deriv (by field_simp)
  · have h2 : HasDerivAt (fun t => (Real.log t)⁻¹) (-(r⁻¹) / (Real.log r) ^ 2) r :=
      (Real.hasDerivAt_log hr0.ne').inv hL.ne
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun t => t * (1 / (t * Real.log t)))
      (by
        filter_upwards [eventually_ne_nhds hr0.ne'] with t ht
        rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul])
    have hL0 := hL.ne
    exact h3.congr_deriv (by field_simp)
  · unfold logMetric; field_simp
  · apply div_pos hpi; apply mul_pos (by positivity) (pow_pos (by linarith) 3)

lemma part4c : Part4c := by
  refine ⟨⟨?_, ?_⟩, fun M hM => ⟨?_, fun τ hτ => ?_⟩⟩
  · rw [Matrix.det_fin_two]; simp [monodromyLog]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [monodromyLog, sympJ2, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.det_fin_two] at hM
    ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  · rw [Matrix.det_fin_two] at hM
    have hR : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast hM
    have hw : (M 1 0 : ℂ) * τ + M 1 1 ≠ 0 := by
      intro h
      have h1 := congrArg Complex.im h
      have h2 := congrArg Complex.re h
      simp at h1 h2
      rcases h1 with h1 | h1
      · simp [h1] at h2; simp [h1, h2] at hM
      · linarith
    have him : (((M 0 0 : ℂ) * τ + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ))).im =
        τ.im / ‖(M 1 0 : ℂ) * τ + (M 1 1 : ℂ)‖ ^ 2 := by
      rw [Complex.div_im, ← Complex.normSq_eq_norm_sq, ← sub_div]
      congr 1
      simp
      linear_combination τ.im * hR
    refine ⟨hw, him, ?_⟩
    rw [him]
    exact div_pos hτ (pow_pos (norm_pos_iff.mpr hw) 2)

end OMA.Aux490440

theorem OMA.solution : type_of% @OMA.S_mo_490440.main := by
  exact ⟨OMA.Aux490440.part1, OMA.Aux490440.part2, OMA.Aux490440.part3, OMA.Aux490440.part4a,
    OMA.Aux490440.part4b, OMA.Aux490440.part4c⟩
