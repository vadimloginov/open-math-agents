import OMAStatements.S_mo_106255
import Mathlib
-- ID: mo-106255
-- UTC: 2026-12-23T02:51:18Z
-- SHA: b336ab1599f9aab66eabae11aed3e7de950a4114
-- Model: GPT-6

open MeasureTheory Real OMA.S_mo_106255

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106255.main) := by
  rintro ⟨_, M, hM, δ, hd, H⟩
  let t := min (min (δ / 2) (M / 32)) (1 / 8)
  have ht : 0 < t := by unfold t; positivity
  have td : t ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have tm : t ≤ M / 32 := (min_le_left _ _).trans (min_le_right _ _)
  have ts : t ≤ 1 / 8 := min_le_right _ _
  let q := 1 + t
  have hq : 1 < q := by unfold q; linarith
  have qp : 0 < q := by linarith
  have tang (x y s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s) :
      x ^ s * (y + s * (y - x)) ≤ y ^ (1 + s) := by
    rcases hx.eq_or_lt with he|hp
    · subst x
      rw [Real.zero_rpow hs.ne', zero_mul]
      positivity
    have h := one_add_mul_self_le_rpow_one_add
      (s := y / x - 1) (by linarith [div_nonneg hy hx]) (p := 1 + s) (by linarith)
    rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy hx,
      le_div_iff₀ (by positivity : 0 < x ^ (1 + s)),
      Real.rpow_add hp, Real.rpow_one] at h
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  have point (f g m : ℝ) :
      (1 - 8*t^2) * (f^2 + m^2)^q ≤ (f^2 + g^2)^q + (2*q*m*(m^2)^t)*(m-g) := by
    let a := f^2 + m^2
    let w := a ^ t
    let v := (m^2)^t
    have ha : 0 ≤ a := by unfold a; positivity
    have hw : 0 ≤ w := by unfold w; positivity
    have hv : v ≤ w := Real.rpow_le_rpow (sq_nonneg _) (by unfold a; nlinarith) ht.le
    have hs := Real.sq_sqrt ha
    have e (x : ℝ) (hx : 0 ≤ x) : x ^ (2*t) = (x^2)^t := by
      rw [Real.rpow_mul hx, Real.rpow_two]
    have b := tang (√a) |m| (2*t) (by positivity) (by positivity) (by positivity)
    rw [e _ (by positivity), hs, Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num)
      (by positivity), Real.rpow_one, e _ (abs_nonneg _), sq_abs] at b
    have bound : |m| * (w-v) ≤ 2*t*√a*w := by
      change w * _ ≤ |m| * v at b
      nlinarith only [b, show 0 ≤ 2*t*|m| *w by positivity]
    have cross : 2*m*(w-v)*(m-g) ≤ w*((m-g)^2 + 4*t^2*a) := by
      calc
        _ ≤ |2*m*(w-v)*(m-g)| := le_abs_self _
        _ = 2*(|m| *(w-v))*|m-g| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv),
            abs_of_pos (by norm_num : (0:ℝ) < 2)]
          ring
        _ ≤ 2*(2*t*√a*w)*|m-g| := by gcongr
        _ ≤ _ := by
          have zz := congrArg (fun z => 4*t^2*w*z) hs
          nlinarith only [zz, mul_nonneg hw (sq_nonneg (|m-g| - 2*t*√a)),
            congrArg (fun z => w*z) (sq_abs (m-g)), Real.sqrt_sq (Real.sqrt_nonneg a)]
    have tan := tang a (f^2+g^2) t ha (by positivity) ht
    change w * _ ≤ (f^2+g^2)^q at tan
    have aq : (f^2+m^2)^q = a*w := by
      unfold q w
      rw [Real.rpow_add_of_nonneg ha (by norm_num) ht.le, Real.rpow_one]
    rw [aq]
    change _ ≤ _ + (2*q*m*v)*(m-g)
    have loss := mul_le_mul_of_nonneg_right (show q ≤ 2 by unfold q; linarith)
      (show 0 ≤ 4*t^2*a*w by positivity)
    have cc := mul_le_mul_of_nonneg_left cross qp.le
    unfold q at cc loss tan ⊢
    unfold a at cc loss tan ⊢
    nlinarith only [cc, loss, tan]
  have bad : 1 + 16*t^2 < 1 + M*(q-1) := by
    unfold q
    nlinarith [mul_pos ht (show 0 < M - 16*t by linarith)]
  apply bad.not_ge
  apply H q hq (by unfold q; linarith)
  refine ⟨by positivity, ?_⟩
  intro Ω _ _ μ _ f g hf hg
  let m := ∫ z, g z ∂μ
  let A := fun x => f x ^ 2 + m^2
  let B := fun x => f x ^ 2 + g x ^ 2
  have sq (u : Ω → ℝ) (hu : MemLp u (ENNReal.ofReal (2*q)) μ) :
      MemLp (fun x => u x ^ 2) (ENNReal.ofReal q) μ := by
    have hh := hu.norm_rpow_div 2
    rw [mul_comm, ENNReal.ofReal_mul qp.le, ENNReal.ofReal_ofNat,
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at hh
    simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hh
  have hA : MemLp A (ENNReal.ofReal q) μ := (sq f hf).add (memLp_const (m^2))
  have hB : MemLp B (ENNReal.ofReal q) μ := (sq f hf).add (sq g hg)
  have ig := hg.integrable (by rw [ENNReal.one_le_ofReal]; linarith)
  have nz : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr qp).ne'
  have nt := ENNReal.ofReal_ne_top (r := q)
  have ia := hA.integrable_norm_rpow nz nt
  have ib := hB.integrable_norm_rpow nz nt
  rw [ENNReal.toReal_ofReal qp.le] at ia ib
  let k := 2*q*m*(m^2)^t
  have ic : Integrable (fun x => k*(m-g x)) μ :=
    ((integrable_const m).sub ig).const_mul k
  have est : (1-8*t^2)*(∫ x, ‖A x‖ ^ q ∂μ) ≤ ∫ x, ‖B x‖ ^ q ∂μ := by
    have aux := integral_mono (ia.const_mul (1-8*t^2)) (ib.add ic)
    have h := aux (by
      intro x
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A x by unfold A; positivity),
        abs_of_nonneg (show 0 ≤ B x by unfold B; positivity)]
      exact point (f x) (g x) m)
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add ib ic, integral_const_mul,
      integral_sub (integrable_const m) ig, integral_const] at h
    simpa [probReal_univ, m] using h
  change lpNorm A _ μ ≤ _ * lpNorm B _ μ
  rw [lpNorm_eq_integral_norm_rpow_toReal nz nt hA.1,
    lpNorm_eq_integral_norm_rpow_toReal nz nt hB.1, ENNReal.toReal_ofReal qp.le]
  let X := ∫ x, ‖A x‖ ^ q ∂μ
  let Y := ∫ x, ‖B x‖ ^ q ∂μ
  have hx : 0 ≤ X := integral_nonneg (fun _ => by positivity)
  have hy : 0 ≤ Y := integral_nonneg (fun _ => by positivity)
  have hc : 1 ≤ (1+16*t^2)*(1-8*t^2) := by
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 16*t^2 by nlinarith)]
  have xy : X ≤ (1+16*t^2)*Y := by
    calc
      X ≤ (1+16*t^2)*(1-8*t^2)*X := le_mul_of_one_le_left hx hc
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left est (by positivity)
  refine (Real.rpow_le_rpow hx xy (by positivity : 0 ≤ q⁻¹)).trans ?_
  rw [Real.mul_rpow (by positivity) hy]
  have small := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+16*t^2 by nlinarith)
    (show q⁻¹ ≤ 1 from inv_le_one_of_one_le₀ hq.le)
  rw [Real.rpow_one] at small
  exact mul_le_mul_of_nonneg_right small (Real.rpow_nonneg hy _)
