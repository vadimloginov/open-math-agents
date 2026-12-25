import OMAStatements.S_mo_285222
import Mathlib

-- ID: mo-285222
-- UTC: 2026-12-25T19:53:55Z
-- SHA: 47af0b2c32c26be6257a4c0e0181ab6c9760c966
-- Model: GPT-6

open Metric

set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_mo_285222.main := by
  intro X Y _ _ _ _ _ _ G H hG hH heq hpos R hR
  let F := fun (e : ℝ) (q : X × Y) => G (q.1, e • q.2) - H (q.1, e • q.2)
  have aux (E B : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup B] [NormedSpace ℝ B] (F : ℝ → E → B)
      (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × E => iteratedFDeriv ℝ n (F z.1) z.2) := by
    induction n with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      refine ContDiff.comp (g := (continuousMultilinearCurryFin0 ℝ E
        B).symm) (f := Function.uncurry F)
        (LinearIsometryEquiv.contDiff _) ?_
      exact hf
    | succ n ih =>
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      refine ContDiff.comp (g := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n+1) => E) B).symm)
        (f := fun z : ℝ × E => fderiv ℝ (iteratedFDeriv ℝ n (F z.1)) z.2)
        (LinearIsometryEquiv.contDiff _) ?_
      exact ContDiff.fderiv (f := fun z : ℝ × E => iteratedFDeriv ℝ n (F z.1))
        (g := Prod.snd) (ih.comp (show ContDiff ℝ (⊤ : ℕ∞)
          (fun z : (ℝ × E) × E => (z.1.1, z.2)) by fun_prop))
        contDiff_snd (by simp)
  have smooth := aux _ _ F (by dsimp [Function.uncurry,F]; fun_prop)
  have bound (r : ℝ) (n : ℕ) : ∃ C : ℝ, ∀ e ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ closedBall (0 : X × Y) r, ‖iteratedFDeriv ℝ n (F e) p‖ ≤ C * e := by
    let D := fun z : ℝ × (X × Y) => iteratedFDeriv ℝ n (F z.1) z.2
    have hd : ContDiff ℝ 1 D := (smooth n).of_le (by simp)
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
      (isCompact_closedBall (0 : X × Y) r)).exists_bound_of_continuousOn
        (hd.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨C, ?_⟩
    intro e he p hp
    have h := ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_closedBall (0 : X × Y) r)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hd.differentiable one_ne_zero z) hC
        (x := (0,p)) (y := (e,p)) ⟨by simp, hp⟩ ⟨he,hp⟩
    have hz : F 0 = fun _ => 0 := by funext q; dsimp [F]; rw [zero_smul, heq]; exact sub_self (H (q.1,0))
    simpa [D, hz, iteratedFDeriv_fun_zero, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg he.1, max_eq_left he.1] using h
  refine ⟨bound R, ?_⟩
  let U := {z : (ℝ × Y) × X × (X × Y) | z.1.1 < H (z.2.1,z.1.2) z.2.2 z.2.2}
  have ho : IsOpen U := by
    have hc := hH.continuous
    exact isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨u,v,hu,_,hu0,hv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ × Y)))
    ((isCompact_closedBall (0 : X) R).prod (isCompact_sphere (0 : X × Y) 1)) ho (by
      rintro ⟨z,x,w⟩ ⟨hz,_,hw⟩
      change z = 0 at hz
      subst z
      apply hpos
      intro hw0
      change w = 0 at hw0
      change w ∈ sphere (0 : X × Y) 1 at hw
      simp [hw0] at hw)
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hu 0 (hu0 (Set.mem_singleton _))
  let c := d / 2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨K,hK⟩ := bound (max R 1) 0
  refine ⟨|K| / c, min c 1, lt_min hc one_pos, ?_⟩
  intro e he x hx th ht a b
  have ht' : ‖th‖ = 1 := by simpa using ht
  have hunit (w : X × Y) (hw : ‖w‖ = 1) : c ≤ H (x,e • th) w w := by
    have hm : (c,e • th) ∈ u := by
      apply hball
      simp only [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        abs_of_pos hc, norm_smul, ht', mul_one, abs_of_pos he.1, max_lt_iff]
      exact ⟨by unfold c; linarith, lt_of_le_of_lt (le_min_iff.mp he.2).1 (by unfold c; linarith)⟩
    exact le_of_lt (hsub (a := ((c,e • th),x,w)) ⟨hm,hv ⟨hx,by simpa using hw⟩⟩)
  let w : X × Y := (a,e • b)
  let A := H (x,e • th)
  have lower : c * ‖w‖ * ‖w‖ ≤ A w w := by
    by_cases hw : w = 0
    · simp [hw]
    have hn := norm_pos_iff.mpr hw
    have hh := hunit (‖w‖⁻¹ • w) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      inv_mul_eq_div, inv_mul_eq_div] at hh
    exact (le_div_iff₀ hn).mp ((le_div_iff₀ hn).mp hh)
  have hnorm : ‖F e (x,th)‖ ≤ |K| * e := by
    have h := hK e ⟨he.1.le,(le_min_iff.mp he.2).2⟩ (x,th) (by
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, ht']
      exact max_le_max (by simpa using hx) le_rfl)
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) he.1.le)
  refine ⟨le_trans (by positivity) lower, ?_⟩
  change |(F e (x,th)) w w| ≤ |K| / c * e * A w w
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖F e (x,th)‖ * ‖w‖ * ‖w‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ |K| * e * ‖w‖ * ‖w‖ := by gcongr
    _ = |K| / c * e * (c * ‖w‖ * ‖w‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (mul_nonneg (by positivity) he.1.le)

