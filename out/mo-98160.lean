import OMAStatements.S_mo_98160
import Mathlib
-- mo-98160 2026-12-21T05:08:28.604Z 2427c2fc02fa6569d7c5f4d713f66166003eb1f7
-- Model: unknown
open OMA.S_mo_98160 Real
open scoped ContDiff
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_98160.main := by
  let X := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let Y := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let T := ContinuousLinearMap.snd ℝ ℂ ℝ
  let F : Block → ℝ := fun p => (X p * X p + Y p * Y p) * T p + X p + 1
  refine ⟨F, fun s => (1,s-2), by unfold F; fun_prop, by fun_prop, ?_, ?_, ?_⟩
  · intro s
    simp [F,X,Y,T]
    <;> ring
  · intro p
    have d := ((((X.hasFDerivAt (x := p)).mul X.hasFDerivAt).add
      (Y.hasFDerivAt.mul Y.hasFDerivAt)).mul T.hasFDerivAt).add X.hasFDerivAt
    have e := (d.add_const (1 : ℝ)).fderiv
    simp only [Pi.mul_apply, Pi.add_apply] at e
    unfold F
    rw [e]
    by_cases h : X p * X p + Y p * Y p = 0
    · have a : X p = 0 := by nlinarith [sq_nonneg (Y p)]
      have b : Y p = 0 := by nlinarith
      refine ⟨(ContinuousLinearMap.id ℝ ℝ).smulRight ((1,0) : Block), fun s => ?_⟩
      simp [X,Y,T] at a b ⊢
      <;> simp [a]
    · refine ⟨(ContinuousLinearMap.id ℝ ℝ).smulRight
        ((0,(X p * X p + Y p * Y p)⁻¹) : Block), fun s => ?_⟩
      simp [X,Y,T] at h ⊢
      simp only [← sq] at h
      field_simp
  let c : ℂ := 2 * π * Complex.I
  let A (n : ℕ) (s : ℝ) : ℂ := c * (smoothTransition (s * 2^n - 1) : ℝ)
  let Z (n : ℕ) (s : ℝ) := Complex.exp (A n s)
  let γ : ℝ → Source := fun s n => (Z n s, -(Z n s).re - 1)
  have az (n : ℕ) : A n 0 = 0 := by
    simp [A]
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro n
    have u := smoothTransition.contDiff (n := ⊤)
    have co : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have v : ContDiff ℝ ∞ (Z n) := by unfold Z A; fun_prop
    exact v.prodMk (((Complex.reCLM.contDiff.comp v).neg).sub contDiff_const)
  · intro s n
    have h : ‖Z n s‖ = 1 := by simp [Z,A,c,Complex.norm_exp]
    have w := Complex.sq_norm (Z n s)
    rw [h, Complex.normSq_apply] at w
    change ((Z n s).re * (Z n s).re + (Z n s).im * (Z n s).im) *
      (-(Z n s).re - 1) + (Z n s).re + 1 = 0
    rw [← w]
    ring
  · intro ε he
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show (2:ℝ)⁻¹ < 1 by norm_num)
    let r := (2:ℝ)⁻¹ ^ n
    have top : A (n+1) r = c := by
      have h : r * 2^(n+1) - 1 = 1 := by
        unfold r
        rw [inv_pow,pow_succ]
        field_simp
        <;> ring
      simp [A,h,smoothTransition.one]
    refine ⟨r, by unfold r; positivity, hn, ?_, ?_⟩
    · funext m
      have h : Z m r = Z m 0 := by
        unfold Z
        rw [az, Complex.exp_zero]
        rcases le_or_gt m n with l|l
        · have b : r * 2^m - 1 ≤ 0 := by
            unfold r
            rw [inv_pow, inv_mul_eq_div, sub_nonpos, div_le_one (by positivity)]
            exact pow_le_pow_right₀ (by norm_num) l
          simp [A,smoothTransition.zero_of_nonpos b]
        · have b : 1 ≤ r * 2^m - 1 := by
            have q := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show n+1 ≤ m from l)
            rw [pow_succ] at q
            unfold r
            rw [inv_pow, inv_mul_eq_div, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
            linarith
          simp [A,smoothTransition.one_of_one_le b,c,Complex.exp_two_pi_mul_I]
      simp [γ,h]
    · rintro ⟨H,hH,hf,h0,h1,hs⟩
      let k := n+1
      let f : C(ℝ × ℝ, ℂ) := ⟨fun p => (H p k).1, by fun_prop⟩
      have nz (p) : f p ∈ ({0} : Set ℂ)ᶜ := by
        intro h
        change (H p k).1 = 0 at h
        have q := hf p k
        simp [F,X,Y,T,h] at q
      have base : Complex.exp 0 = f (0,0) := by
        change _ = (H (0,0) k).1
        rw [(hs 0).1]
        simp [γ,Z,az]
      obtain ⟨L,⟨l0,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f base nz
      have lift (p) : Complex.exp (L p) = (H p k).1 := congrFun hl p
      have line (g : ℝ → ℝ × ℝ) (hg : Continuous g) (b : ∀ t, H (g t) = γ 0) (t u : ℝ) :
          L (g t) = L (g u) := by
        apply Complex.isCoveringMap_exp.const_of_comp (L.continuous.comp hg) _ t u
        intro i j
        apply Subtype.ext
        simp only [Function.comp_apply,lift,b]
      have end0 : L (0,1) = 0 := by
        calc
          _ = L (1,1) := line (fun t => (t,1)) (by fun_prop) (fun t => (hs t).2) 0 1
          _ = L (1,0) := line (fun s => (1,s)) (by fun_prop) h1 1 0
          _ = L (0,0) := line (fun t => (t,0)) (by fun_prop) (fun t => (hs t).1) 1 0
          _ = 0 := l0
      have u := smoothTransition.continuous
      have eq : (fun s : ℝ => L (0,s)) = fun s => A k (r * smoothTransition s) := by
        apply Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by unfold A; fun_prop) _ 0
        · simp [smoothTransition.zero,l0,az]
        · funext s
          apply Subtype.ext
          simp only [Function.comp_apply,lift,h0,γ,Z]
      have bad := congrFun eq 1
      simp [end0,smoothTransition.one,k,top] at bad
      exact (show c ≠ 0 by unfold c; exact mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) bad.symm

