import OMAStatements.S_mo_137537
import Mathlib

-- Problem: mo-137537
-- Upstream: https://mathoverflow.net/questions/137537
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open intervalIntegral
open MeasureTheory (volume)

theorem OMA.solution : type_of% @OMA.S_mo_137537.main := by
  constructor
  · intro L a u c d e r hL ha hc hd cd ce cr eq h0 h1
    have cc : ContinuousOn c (Set.Icc 0 L) :=
      fun x hx => (hc x hx).continuousAt.continuousWithinAt
    have idd := cd.intervalIntegrable_of_Icc (μ := volume) hL
    have ie := ce.intervalIntegrable_of_Icc (μ := volume) hL
    have ic : IntervalIntegrable (fun x => (c x)^2) volume 0 L := (cc.pow 2).intervalIntegrable_of_Icc (μ := volume) hL
    have ir : IntervalIntegrable (fun x => r x * c x) volume 0 L := (cr.mul cc).intervalIntegrable_of_Icc (μ := volume) hL
    have iu : IntervalIntegrable (fun x => u * (d x * c x)) volume 0 L := ((continuousOn_const (c := u)).mul (cd.mul cc)).intervalIntegrable_of_Icc
      (μ := volume) hL
    have he : IntervalIntegrable (fun x => e x * c x) volume 0 L := (ce.mul cc).intervalIntegrable_of_Icc (μ := volume) hL
    rw [← Set.uIcc_of_le hL] at hc hd
    have z := integral_mul_deriv_eq_deriv_mul hc hc idd idd
    simp only [h0, h1, zero_mul, sub_zero, zero_sub, mul_comm (c _) (d _)] at z
    have drift : (∫ x in (0 : ℝ)..L, u * (d x * c x)) = 0 := by
      rw [integral_const_mul, show (∫ x in (0 : ℝ)..L, d x * c x) = 0 by linarith, mul_zero]
    have p := integral_mul_deriv_eq_deriv_mul hd hc ie idd
    simp only [h0, h1, mul_zero, sub_zero, zero_sub, ← sq] at p
    have energy : (∫ x in (0 : ℝ)..L, (d x)^2) + a * (∫ x in (0 : ℝ)..L, (c x)^2) =
        ∫ x in (0 : ℝ)..L, r x * c x := by
      have t : (∫ x in (0 : ℝ)..L, r x * c x) =
          ∫ x in (0 : ℝ)..L, u * (d x * c x) - e x * c x + a * (c x)^2 := by
        apply integral_congr
        rw [Set.uIcc_of_le hL]
        intro x hx
        dsimp
        linear_combination -c x * eq x hx
      rw [integral_add (iu.sub he) (ic.const_mul a), integral_sub iu he, drift,
        integral_const_mul] at t
      linarith
    refine ⟨by simpa only [mul_assoc] using drift, energy, ?_, ?_⟩
    · have h : (∫ x in (0 : ℝ)..L, r x * c x - a / 2 * (c x)^2) ≤
          ∫ x in (0 : ℝ)..L, 1 / (2*a) * (r x)^2 := by
        apply integral_mono_on hL (ir.sub (ic.const_mul _))
          (((cr.pow 2).intervalIntegrable_of_Icc hL).const_mul _)
        intro x _
        dsimp
        field_simp
        nlinarith [sq_nonneg (r x - a * c x)]
      rw [integral_sub ir (ic.const_mul _), integral_const_mul, integral_const_mul] at h
      linarith
    · intro hr x hx
      rcases hL.eq_or_lt with hl | hl
      · rw [show x = 0 by exact le_antisymm (hx.2.trans hl.ge) hx.1, h0]
      by_contra hn
      have pos := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl
        (continuousOn_const (c := (0 : ℝ))) (cc.pow 2) (fun y _ => sq_nonneg (c y))
        ⟨x, hx, sq_pos_of_ne_zero hn⟩
      simp only [integral_zero, Pi.pow_apply] at pos
      have zr : (∫ y in (0 : ℝ)..L, r y * c y) = 0 := by
        refine Eq.trans ?_ (integral_zero (a := (0 : ℝ)) (b := L) (μ := volume) (E := ℝ))
        apply integral_congr
        rw [Set.uIcc_of_le hL]
        intro y hy
        simp [hr y hy]
      have nd : 0 ≤ ∫ y in (0 : ℝ)..L, (d y)^2 :=
        integral_nonneg hL (fun y _ => sq_nonneg _)
      linarith [mul_pos ha pos]
  · intro H n m b f a M c ha hb hf he
    rw [hb, add_zero] at he
    have h := (le_abs_self _).trans hf
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (he.le.trans h) ha.le,
      sq_nonneg (M - a * n c)]
