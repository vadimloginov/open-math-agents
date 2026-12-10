import OMAStatements.S_mo_332979
import Mathlib

-- Problem: mo-332979
-- Upstream: https://mathoverflow.net/questions/332979
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_332979

open OMA.S_mo_332979 Complex

noncomputable def w0 : ℝ := Real.sqrt 2

noncomputable def Xf (q : ℂ × ℝ) : ℂ × ℝ := ((w0 : ℂ) * I * q.1, 0)

noncomputable def Yf (p : ℂ × ℂ) : ℂ × ℂ :=
  (I * ((1 + w0 * square p.2 : ℝ) : ℂ) * p.1, I * ((1 - w0 * square p.1 : ℝ) : ℂ) * p.2)

noncomputable def γf (t : ℝ) : ℂ × ℝ := (Complex.exp (((w0 * t : ℝ) : ℂ) * I), 0)

noncomputable def Φf (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp ((((1 + w0 * square p.2) * t : ℝ) : ℂ) * I) * p.1,
   Complex.exp ((((1 - w0 * square p.1) * t : ℝ) : ℂ) * I) * p.2)

theorem sq_exp (r : ℝ) (z : ℂ) : square (Complex.exp ((r : ℂ) * I) * z) = square z := by
  simp [square, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]

theorem square_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n square := by
  have := contDiff_norm_sq ℝ (E := ℂ) (n := n)
  convert this using 1
  funext z
  simp [square, Complex.normSq_eq_norm_sq]

theorem fderiv_eq_of_curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (c : ℝ → E) (x v : E) (u : F)
    (hf : DifferentiableAt ℝ f x) (hc0 : c 0 = x) (hc : HasDerivAt c v 0)
    (hfc : HasDerivAt (f ∘ c) u 0) : fderiv ℝ f x v = u := by
  subst hc0
  exact (hf.hasFDerivAt.comp_hasDerivAt 0 hc).unique hfc

theorem hasDerivAt_expI (a : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((a * s : ℝ) : ℂ) * I))
      (Complex.exp (((a * t : ℝ) : ℂ) * I) * ((a : ℂ) * I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((a * s : ℝ) : ℂ)) ((a * 1 : ℝ) : ℂ) t :=
    ((hasDerivAt_id t).const_mul a).ofReal_comp
  have h2 := (h1.mul_const I).cexp
  convert h2 using 1
  push_cast; ring

theorem central_fderiv (z : ℂ) :
    fderiv ℝ central z ((w0 : ℂ) * I * z) =
      ((w0 : ℂ) * I * z / (Real.sqrt (1 + square z) : ℂ), 0) := by
  have hpos : 0 < 1 + square z := by
    have : 0 ≤ square z := Complex.normSq_nonneg z
    linarith
  have hs : DifferentiableAt ℝ (fun z => Real.sqrt (1 + square z)) z :=
    ((square_contDiff (n := 1)).differentiable one_ne_zero z |>.const_add 1).sqrt hpos.ne'
  have hsne : Real.sqrt (1 + square z) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinv : DifferentiableAt ℝ (fun z => (Real.sqrt (1 + square z))⁻¹) z := hs.inv hsne
  have hcen : central = fun z => (z * (((Real.sqrt (1 + square z))⁻¹ : ℝ) : ℂ),
      (Real.sqrt (1 + square z))⁻¹) := by
    funext z; simp [central, div_eq_mul_inv]
  have hdiff : DifferentiableAt ℝ central z := by
    rw [hcen]
    refine DifferentiableAt.prodMk ?_ hinv
    exact differentiableAt_id.mul (Complex.ofRealCLM.differentiableAt.comp z hinv)
  apply fderiv_eq_of_curve central (fun θ => Complex.exp (((w0 * θ : ℝ) : ℂ) * I) * z) z
  · exact hdiff
  · simp
  · exact ((hasDerivAt_expI w0 0).mul_const z).congr_deriv (by simp)
  · have hfun : central ∘ (fun θ : ℝ => Complex.exp (((w0 * θ : ℝ) : ℂ) * I) * z) =
        fun θ => (Complex.exp (((w0 * θ : ℝ) : ℂ) * I) * z / (Real.sqrt (1 + square z) : ℂ),
          (Real.sqrt (1 + square z))⁻¹) := by
      funext θ
      simp only [Function.comp, central, sq_exp]
    rw [hfun]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    exact (((hasDerivAt_expI w0 0).mul_const z).div_const
      ((Real.sqrt (1 + square z) : ℂ))).congr_deriv (by simp)

theorem hopf_diff (p : ℂ × ℂ) : DifferentiableAt ℝ hopf p := by
  have : ContDiff ℝ 1 hopf := by
    unfold hopf
    refine ContDiff.prodMk ?_ ?_
    · have hs : ContDiff ℝ 1 (fun p : ℂ × ℂ => star p.2) := by
        have := Complex.conjCLE.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (n := 1))
        convert this using 1
        funext q; simp
      exact (contDiff_const.mul contDiff_fst).mul hs
    · exact (square_contDiff.comp contDiff_fst).sub (square_contDiff.comp contDiff_snd)
  exact this.differentiable one_ne_zero p

theorem hopf_fderiv (p : ℂ × ℂ) (hp : p ∈ sphere3) :
    fderiv ℝ hopf p (Yf p - vertical p) = Xf (hopf p) := by
  have hr : square p.1 + square p.2 = 1 := hp
  have hrC : ((square p.1 : ℝ) : ℂ) + ((square p.2 : ℝ) : ℂ) = 1 := by exact_mod_cast hr
  apply fderiv_eq_of_curve hopf
    (fun t => (Complex.exp (((w0 * square p.2 * t : ℝ) : ℂ) * I) * p.1,
      Complex.exp (((-(w0 * square p.1) * t : ℝ) : ℂ) * I) * p.2)) p
  · exact hopf_diff p
  · simp
  · refine (((hasDerivAt_expI (w0 * square p.2) 0).mul_const p.1).prodMk
      ((hasDerivAt_expI (-(w0 * square p.1)) 0).mul_const p.2)).congr_deriv ?_
    ext <;> simp [Yf, vertical] <;> ring
  · have hfun : hopf ∘ (fun t : ℝ => (Complex.exp (((w0 * square p.2 * t : ℝ) : ℂ) * I) * p.1,
        Complex.exp (((-(w0 * square p.1) * t : ℝ) : ℂ) * I) * p.2)) =
        fun t => (2 * Complex.exp (((w0 * t : ℝ) : ℂ) * I) * (p.1 * star p.2),
          square p.1 - square p.2) := by
      funext t
      simp only [Function.comp, hopf, sq_exp]
      congr 1
      rw [star_mul', Complex.star_def, ← Complex.exp_conj]
      have : 2 * (Complex.exp (((w0 * square p.2 * t : ℝ) : ℂ) * I) * p.1) *
          (Complex.exp ((starRingEnd ℂ) (((-(w0 * square p.1) * t : ℝ) : ℂ) * I)) * (starRingEnd ℂ) p.2)
          = 2 * (Complex.exp (((w0 * square p.2 * t : ℝ) : ℂ) * I +
            (starRingEnd ℂ) (((-(w0 * square p.1) * t : ℝ) : ℂ) * I))) * (p.1 * (starRingEnd ℂ) p.2) := by
        rw [Complex.exp_add]; ring
      rw [this]
      congr 3
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination ((w0 : ℂ) * (t : ℂ) * I) * hrC
    rw [hfun]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    refine (((hasDerivAt_expI w0 0).const_mul 2).mul_const (p.1 * star p.2)).congr_deriv ?_
    simp [hopf]
    ring

theorem ofReal_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (f : E → ℝ) (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

theorem exp_one_real {r : ℝ} (h : Complex.exp ((r : ℂ) * I) = 1) :
    ∃ n : ℤ, r = n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linear_combination this

end OMA.Aux_mo_332979

open OMA.Aux_mo_332979 OMA.S_mo_332979 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_332979.main := by
  have hw : 0 < w0 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨w0, hw.ne', Xf, Yf, γf, Φf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_fst).prodMk contDiff_const
  · refine ContDiff.prodMk ?_ ?_
    · exact (contDiff_const.mul (ofReal_cd _ (contDiff_const.add
        (contDiff_const.mul (square_contDiff.comp contDiff_snd))))).mul contDiff_fst
    · exact (contDiff_const.mul (ofReal_cd _ (contDiff_const.sub
        (contDiff_const.mul (square_contDiff.comp contDiff_fst))))).mul contDiff_snd
  · intro z
    rw [central_fderiv]
    constructor
    · exact Prod.ext (by simp [Xf, central]; ring) rfl
    · exact Prod.ext (by simp [Xf, central]; ring) (by simp [Xf])
  · intro q _
    simp [dot2, Xf, Complex.mul_re, Complex.mul_im]
    ring
  · intro p hp
    have hr : square p.1 + square p.2 = 1 := hp
    refine ⟨?_, ?_, ?_, hopf_fderiv p hp⟩
    · show square (2 * p.1 * star p.2) + (square p.1 - square p.2) ^ 2 = 1
      have h4 : Complex.normSq 2 = 4 := by simp; norm_num
      simp only [square, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, h4] at hr ⊢
      linear_combination (Complex.normSq p.1 + Complex.normSq p.2 + 1) * hr
    · simp [dot3, Yf, Complex.mul_re, Complex.mul_im]
      ring
    · simp [dot3, Yf, vertical, Complex.mul_re, Complex.mul_im, square, Complex.normSq_apply]
      ring
  · intro t
    constructor
    · show square (Complex.exp (((w0 * t : ℝ) : ℂ) * I)) + (0 : ℝ) ^ 2 = 1
      have := sq_exp (w0 * t) 1
      rw [mul_one] at this
      rw [this]
      simp [square]
    · exact ((hasDerivAt_expI w0 t).prodMk (hasDerivAt_const t (0 : ℝ))).congr_deriv
        (by simp [Xf, γf]; ring)
  · refine ⟨2 * Real.pi / w0, div_pos (by positivity) hw, fun t => ?_⟩
    have e : w0 * (t + 2 * Real.pi / w0) = w0 * t + 2 * Real.pi := by
      field_simp
    simp only [γf, e]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · refine ⟨Real.pi / w0, fun h => ?_⟩
    have h1 := congrArg Prod.fst h
    have e : w0 * (Real.pi / w0) = Real.pi := by field_simp
    simp only [γf, e, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Complex.exp_pi_mul_I] at h1
    norm_num at h1
  · intro p hp
    refine ⟨by simp [Φf], fun s t => ?_, fun t => ⟨?_, ?_⟩⟩
    · simp only [Φf, sq_exp, Prod.mk.injEq]
      constructor <;> (rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
    · show square (Φf t p).1 + square (Φf t p).2 = 1
      simp only [Φf, sq_exp]; exact hp
    · refine (((hasDerivAt_expI _ t).mul_const p.1).prodMk
        ((hasDerivAt_expI _ t).mul_const p.2)).congr_deriv ?_
      simp only [Yf, Φf, sq_exp]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · rintro p hp ⟨t0, ht0⟩
    have hr : square p.1 + square p.2 = 1 := hp
    have hrC : ((square p.1 : ℝ) : ℂ) + ((square p.2 : ℝ) : ℂ) = 1 := by exact_mod_cast hr
    have h1 : Complex.exp (((w0 * t0 : ℝ) : ℂ) * I) = 2 * p.1 * star p.2 :=
      congrArg Prod.fst ht0
    have h2 : (0 : ℝ) = square p.1 - square p.2 := congrArg Prod.snd ht0
    have hr1 : square p.1 = 1 / 2 := by linarith
    have hr2 : square p.2 = 1 / 2 := by linarith
    have hp1 : p.1 ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_mul] at h1; exact Complex.exp_ne_zero _ h1
    have hp2 : p.2 ≠ 0 := by
      intro h0; rw [h0, star_zero, mul_zero] at h1; exact Complex.exp_ne_zero _ h1
    constructor
    · intro t
      refine ⟨t0 + t, ?_⟩
      simp only [γf, hopf, Φf, sq_exp]
      refine Prod.ext ?_ ?_
      · simp only
        rw [star_mul', Complex.star_def, ← Complex.exp_conj]
        rw [Complex.star_def] at h1
        have hAB : Complex.exp ((((1 + w0 * square p.2) * t : ℝ) : ℂ) * I) *
            Complex.exp ((starRingEnd ℂ) ((((1 - w0 * square p.1) * t : ℝ) : ℂ) * I)) =
            Complex.exp (((w0 * t : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          linear_combination ((w0 : ℂ) * (t : ℂ) * I) * hrC
        calc Complex.exp (((w0 * (t0 + t) : ℝ) : ℂ) * I)
            = Complex.exp (((w0 * t0 : ℝ) : ℂ) * I) * Complex.exp (((w0 * t : ℝ) : ℂ) * I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
          _ = (2 * p.1 * (starRingEnd ℂ) p.2) *
              (Complex.exp ((((1 + w0 * square p.2) * t : ℝ) : ℂ) * I) *
              Complex.exp ((starRingEnd ℂ) ((((1 - w0 * square p.1) * t : ℝ) : ℂ) * I))) := by
              rw [h1, hAB]
          _ = _ := by ring
      · simp only
        linarith
    · intro T hT heq
      have e1 : (Complex.exp ((((1 + w0 * square p.2) * T : ℝ) : ℂ) * I) - 1) * p.1 = 0 := by
        have := congrArg Prod.fst heq
        simp only [Φf] at this
        linear_combination this
      have e2 : (Complex.exp ((((1 - w0 * square p.1) * T : ℝ) : ℂ) * I) - 1) * p.2 = 0 := by
        have := congrArg Prod.snd heq
        simp only [Φf] at this
        linear_combination this
      obtain ⟨n, hn⟩ := exp_one_real (sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hp1))
      obtain ⟨m, hm⟩ := exp_one_real (sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hp2))
      rw [hr2] at hn
      rw [hr1] at hm
      have hsum : 2 * T = ((n : ℝ) + m) * (2 * Real.pi) := by linear_combination hn + hm
      have hdiff : w0 * T = ((n : ℝ) - m) * (2 * Real.pi) := by linear_combination hn - hm
      have hnm : ((n : ℝ) + m) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hsum; exact hT (by linarith)
      have key : w0 * ((n : ℝ) + m) = 2 * ((n : ℝ) - m) := by
        apply mul_right_cancel₀ Real.pi_ne_zero
        linear_combination (-1 / 2 * w0) * hsum + hdiff
      refine irrational_sqrt_two ⟨2 * (n - m) / (n + m), ?_⟩
      push_cast
      rw [div_eq_iff hnm]
      unfold w0 at key
      linarith
