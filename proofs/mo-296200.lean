import OMAStatements.S_mo_296200
import Mathlib

-- Problem: mo-296200
-- Upstream: https://mathoverflow.net/questions/296200
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)






namespace OMA.Aux_mo_296200
open Real Set

lemma cut (e x : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    HasDerivAt (fun t => max (e-t) 0 ^ n)
      (-(n : ℝ) * max (e-x) 0 ^ (n-1)) x := by
  have h : HasDerivAt (fun t => (e-t)^n) (-(n : ℝ) * (e-x)^(n-1)) x := by
    convert! ((hasDerivAt_id' x).const_sub e).pow n using 1
    all_goals first | rfl | ring
  have hn' : n - 1 ≠ 0 := by omega
  rcases lt_trichotomy x e with hx | rfl | hx
  · rw [max_eq_left (sub_nonneg.mpr hx.le)]
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with t ht
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt ht))]
  · simp only [sub_self, max_self, zero_pow hn', mul_zero] at h ⊢
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
    apply HasDerivWithinAt.union
    · apply h.hasDerivWithinAt.congr
      · intro t ht
        rw [max_eq_left (sub_nonneg.mpr ht)]
      · simp
    · apply (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr
      · intro t ht
        rw [max_eq_right (sub_nonpos.mpr ht), zero_pow (by omega : n ≠ 0)]
      · simp [show n ≠ 0 by omega]
  · rw [max_eq_right (sub_nonpos.mpr hx.le), zero_pow hn', mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt ht)), zero_pow (by omega : n ≠ 0)]

lemma bound (f g h : ℝ → ℝ) (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (h x) x) (hf : f 0 = 0) (hg : g 0 = 1)
    (b : ℝ) (hb : 0 < b) (le : ∀ x ∈ Ioo 0 b, f x ≤ h x) :
    1 ≤ (g b - f b) * exp b := by
  let w := fun x => (g x - f x) * exp x
  have dw (x) : HasDerivAt w ((h x - f x) * exp x) x := by
    convert! ((dg x).fun_sub (df x)).fun_mul (hasDerivAt_exp x) using 1
    all_goals first | rfl | ring
  have m : MonotoneOn w (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun x _ => (dw x).continuousAt.continuousWithinAt)
      (fun x _ => (dw x).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(dw x).deriv]
    exact mul_nonneg (sub_nonneg.mpr (le x hx)) (exp_pos x).le
  simpa [w, hf, hg] using m (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le

end OMA.Aux_mo_296200
open Real Set OMA.Aux_mo_296200

theorem OMA.solution : type_of% @OMA.S_mo_296200.main := by
  constructor
  · intro a e ha he he1
    have ap : 0 < a := by linarith
    let u := fun c => a * (e * cosh c - 3 * sinh c)
    have hu : Continuous u := by unfold u; fun_prop
    have lo : u e < e := by
      have hh := exp_le_one_iff.mpr (neg_nonpos.mpr he.le)
      rw [← cosh_sub_sinh] at hh
      have hs := self_le_sinh_iff.mpr he.le
      have hc := cosh_pos e
      have h : e * cosh e - 3 * sinh e < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hh he.le,
          mul_le_mul_of_nonneg_right he1 (show 0 ≤ sinh e by linarith)]
      exact (mul_neg_of_pos_of_neg ap h).trans he
    have hi : e < u 0 := by simp [u]; nlinarith
    obtain ⟨c, hc, eq⟩ := intermediate_value_Ioo' he.le hu.continuousOn
      (show e ∈ Ioo (u e) (u 0) from ⟨lo, hi⟩)
    let k := a * sinh c / e^3
    have sk := sinh_pos_iff.mpr hc.1
    have kp : 0 < k := by unfold k; positivity
    let f := fun x => a * sinh (x-c) + k * max (e-x) 0 ^ 3
    let g := fun x => a * cosh (x-c) - 3*k * max (e-x) 0 ^ 2
    let h := fun x => a * sinh (x-c) + 6*k * max (e-x) 0
    have df (x) : HasDerivAt f (g x) x := by
      unfold f g
      convert! (((hasDerivAt_id' x).sub_const c).sinh.const_mul a).fun_add
        ((cut e x 3 (by decide)).const_mul k) using 1
      norm_num
      ring
    have dg (x) : HasDerivAt g (h x) x := by
      unfold g h
      convert! (((hasDerivAt_id' x).sub_const c).cosh.const_mul a).fun_sub
        ((cut e x 2 le_rfl).const_mul (3*k)) using 1
      norm_num
      ring
    have hf : f 0 = 0 := by
      simp [f, k, max_eq_left he.le]
      field_simp
      ring
    have hg : g 0 = 1 := by
      unfold u at eq
      simp [g, k, max_eq_left he.le]
      field_simp
      linarith
    have le (x : ℝ) (hx : 0 < x) : f x ≤ h x := by
      have m := le_max_right (e-x) (0:ℝ)
      have n : max (e-x) 0 ≤ 1 := max_le (by linarith) zero_le_one
      apply add_le_add_right
      calc
        _ ≤ k * (6 * max (e-x) 0) := by
          apply mul_le_mul_of_nonneg_left _ kp.le
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (by nlinarith) m
        _ = _ := by ring
    refine ⟨c, f, g, h, hc.1, hc.2, df, dg, ?_, hf, hg, ?_, ?_⟩
    · unfold h
      fun_prop
    · intro x hx
      simp [f, max_eq_right (sub_nonpos.mpr hx)]
    intro x hx
    have sm : StrictMonoOn (fun t => f t * exp (-t)) (Icc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      · exact fun t _ => ((df t).continuousAt.mul (continuousAt_id.neg.rexp)).continuousWithinAt
      rw [interior_Icc]
      intro t ht
      have b := bound f g h df dg hf hg t ht.1 (fun y hy => le y hy.1)
      have p : 0 < g t - f t := pos_of_mul_pos_left (by linarith : 0 < (g t - f t) * exp t) (exp_pos t).le
      rw [((df t).fun_mul (hasDerivAt_id' t).fun_neg.exp).deriv]
      try dsimp
      nlinarith [mul_pos p (exp_pos (-t))]
    have q := sm (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
    simp only [hf, zero_mul] at q
    have fx := pos_of_mul_pos_left q (exp_pos (-x)).le
    exact ⟨fx, (div_le_iff₀ fx).mpr (by linarith [le x hx])⟩
  · intro a e ha he f g h df dg hf hg matchf le
    have ge : g e = a * cosh e := by
      have d : HasDerivWithinAt f (a * cosh e) (Ici e) e :=
        ((hasDerivAt_sinh e).const_mul a).hasDerivWithinAt.congr
          (fun t ht => matchf t ht) (matchf e le_rfl)
      exact ((df e).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici e)).symm.trans
        (d.derivWithin (uniqueDiffWithinAt_Ici e))
    let w := fun t => g t * sinh t - f t * cosh t
    have dw (t) : HasDerivAt w ((h t - f t) * sinh t) t := by
      convert! ((dg t).fun_mul (hasDerivAt_sinh t)).fun_sub
        ((df t).fun_mul (hasDerivAt_cosh t)) using 1
      ring
    have m : MonotoneOn w (Icc 0 e) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
        (fun t _ => (dw t).continuousAt.continuousWithinAt)
        (fun t _ => (dw t).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro t ht
      rw [(dw t).deriv]
      exact mul_nonneg (sub_nonneg.mpr (le t ht)) (sinh_pos_iff.mpr ht.1).le
    have wz : w 0 = 0 := by simp [w,hf]
    have we : w e = 0 := by unfold w; rw [ge, matchf e le_rfl]; ring
    have eq (t) (ht : t ∈ Ioo 0 e) : h t = f t := by
      have d : HasDerivAt w 0 t := by
        apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        have hy' := Ioo_subset_Icc_self hy
        exact le_antisymm ((m hy' (right_mem_Icc.mpr he.le) hy.2.le).trans_eq we)
          (wz.symm.trans_le (m (left_mem_Icc.mpr he.le) hy' hy.1.le))
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((dw t).unique d)).resolve_right
        (sinh_pos_iff.mpr ht.1).ne')
    let v := fun t => (g t - f t) * exp t
    have dv (t) : HasDerivAt v ((h t - f t) * exp t) t := by
      convert! ((dg t).fun_sub (df t)).fun_mul (hasDerivAt_exp t) using 1
      ring
    have n : AntitoneOn v (Icc 0 e) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
        (fun t _ => (dv t).continuousAt.continuousWithinAt)
        (fun t _ => (dv t).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro t ht
      simp [(dv t).deriv, eq t ht]
    have b := n (left_mem_Icc.mpr he.le) (right_mem_Icc.mpr he.le) he.le
    unfold v at b
    rw [ge, matchf e le_rfl, ← mul_sub, cosh_sub_sinh, mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, hg, hf] at b
    linarith
