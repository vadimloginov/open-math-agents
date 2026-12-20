import OMAStatements.S_mo_279723
import Mathlib

-- Problem: mo-279723
-- Upstream: https://mathoverflow.net/questions/279723
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_279723
open OMA.S_mo_279723 Set
open scoped ContDiff Topology

lemma agree {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ t ≤ 0, f t = g t) (t : ℝ) (ht : t ≤ 0) : deriv f t = deriv g t := by
  have u := uniqueDiffOn_Iic 0 t ht
  rw [← ((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt.hasDerivWithinAt.derivWithin u,
      ← ((contDiff_infty_iff_deriv.mp hg).1 t).hasDerivAt.hasDerivWithinAt.derivWithin u]
  exact derivWithin_congr (fun _ hx => h _ hx) (h t ht)

def q (x : V) := x.1 * x.2

lemma cq : ContDiff ℝ ∞ q := contDiff_fst.mul contDiff_snd

lemma smooth (p : (ℝ → ℝ) × (ℝ → ℝ)) (hp : compatible p) :
    ContDiff ℝ ∞ (joinSheets p) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing p with
  | _ =>
    let d := (deriv p.1, deriv p.2)
    obtain ⟨ha,hb,h⟩ := hp
    have da := contDiff_infty_iff_deriv.mp ha
    have db := contDiff_infty_iff_deriv.mp hb
    have hd : compatible d := ⟨da.2, db.2, agree ha hb h⟩
    have D (x : V) : HasFDerivAt (joinSheets p)
        (joinSheets d x • fderiv ℝ q x) x := by
      have Q := ((cq.differentiable (by simp)) x).hasFDerivAt
      have A := (da.1 (q x)).hasDerivAt.comp_hasFDerivAt x Q
      have B := (db.1 (q x)).hasDerivAt.comp_hasFDerivAt x Q
      rcases lt_trichotomy x.1 0 with hx|hx|hx
      · rw [joinSheets, if_neg hx.not_gt]
        apply B.congr_of_eventuallyEq
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hx)] with y hy
        exact if_neg (not_lt.mpr (le_of_lt hy))
      · rw [joinSheets, if_neg (by simp [hx])]
        have e : q x ≤ 0 := by simp [q,hx]
        rw [agree ha hb h _ e] at A
        apply hasFDerivWithinAt_univ.mp
        have U : (univ : Set V) = {y | 0 < y.1} ∪ {y | ¬ 0 < y.1} := by ext; simp; exact lt_or_ge _ _
        rw [U]
        exact (A.hasFDerivWithinAt.congr (fun y hy => if_pos hy)
          (by simp [hx, Function.comp, q, h 0 le_rfl])).union
          (B.hasFDerivWithinAt.congr (fun y hy => if_neg hy)
          (by simp [hx,Function.comp,q,h 0 le_rfl]))
      · rw [joinSheets, if_pos hx]
        apply A.congr_of_eventuallyEq
        filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with y hy
        exact if_pos hy
    have df : Differentiable ℝ (joinSheets p) := fun x => (D x).differentiableAt
    first
    | exact contDiff_zero.mpr df.continuous
    | rename_i m ih
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨df, by simp, ?_⟩
      rw [show fderiv ℝ (joinSheets p) = _ from funext fun x => (D x).fderiv]
      exact (ih d hd).smul (contDiff_infty.mp (cq.fderiv_right (by simp)) m)


lemma recover (f : V → ℝ) (hf : invariant f) :
    compatible (branches f) ∧ joinSheets (branches f) = f := by
  obtain ⟨cf,scale,swap⟩ := hf
  have a : ContDiff ℝ ∞ (branches f).1 := cf.comp (contDiff_const.prodMk contDiff_id)
  have b : ContDiff ℝ ∞ (branches f).2 := cf.comp (contDiff_const.prodMk contDiff_id.neg)
  have neg (u v : ℝ) (hu : u < 0) : f (-1, -(u*v)) = f (u,v) := by
    simpa [hu.ne] using (scale (-u) (neg_pos.mpr hu) (-1) (-(u*v))).symm
  have eq : EqOn (branches f).1 (branches f).2 (Iio 0) := by
    intro t ht
    simpa [branches, swap t 1] using (neg t 1 ht).symm
  have e := eq.closure a.continuous b.continuous
  rw [closure_Iio] at e
  have hp : compatible (branches f) := ⟨a,b,fun _ ht => e ht⟩
  refine ⟨hp, ?_⟩
  funext x
  obtain ⟨u,v⟩ := x
  suffices (fun t => joinSheets (branches f) (t,v)) = fun t => f (t,v) from congrFun this u
  apply Continuous.ext_on (dense_compl_singleton 0)
    ((smooth _ hp).continuous.comp (continuous_id.prodMk continuous_const))
    (cf.continuous.comp (continuous_id.prodMk continuous_const))
  intro t ht
  change (if 0 < t then f (1,t*v) else f (-1,-(t*v))) = f (t,v)
  rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h|h
  · rw [if_neg h.not_gt, neg t v h]
  · rw [if_pos h]
    simpa [h.ne'] using (scale t h 1 (t*v)).symm


end OMA.Aux_mo_279723

open OMA.S_mo_279723 OMA.Aux_mo_279723 Set
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_279723.main := by
  refine ⟨recover, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨⟨smooth p hp, ?_, ?_⟩, ?_⟩
    · intro a ha u v
      have e : a * u * (v / a) = u * v := by field_simp
      simp only [joinSheets, e, mul_pos_iff_of_pos_left ha]
    · intro u v
      simp only [joinSheets, mul_comm v u]
      split_ifs with hv hu hu
      · rfl
      · exact hp.2.2 _ (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) hv.le)
      · exact (hp.2.2 _ (mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt hv))).symm
      · rfl
    · ext t <;> simp [branches, joinSheets]
  · intro f hf
    obtain ⟨⟨a,b,_⟩,e⟩ := recover f hf
    refine ⟨_, _, a.add b, a.mul b, fun x => ?_⟩
    rw [← congrFun e x]
    simp only [joinSheets]
    split <;> ring
  · rintro ⟨n,g,hg,gen⟩
    have H (i : Fin n) := contDiff_infty_iff_deriv.mp (hg i).1
    have Z (i : Fin n) (t : ℝ) (ht : t ≤ 0) : deriv (g i) t = 0 := by
      simpa using agree (hg i).1 (contDiff_const (c := (0 : ℝ))) (hg i).2 t ht
    choose a ca ea using fun i => gen _ (H i).2 (Z i)
    let G := fun t i => g i t
    let D := fun t i => deriv (g i) t
    have hd (t : ℝ) : HasDerivAt G (D t) t :=
      hasDerivAt_pi.mpr fun i => ((H i).1 t).hasDerivAt
    let A := fun t i => ∑ j, ‖a i j t‖
    have cA : Continuous A := continuous_pi fun i =>
      continuous_finsetSum _ fun j _ => (ca i j).norm
    obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      cA.continuousOn
    have bound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖D t‖ ≤ K * ‖G t‖ := by
      have k := hK t ⟨ht.1,ht.2.le⟩
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans k) (norm_nonneg _))).mpr
      intro i
      change ‖deriv (g i) t‖ ≤ _
      rw [ea i t]
      calc
        _ ≤ ∑ j, ‖a i j t * g j t‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖a i j t‖ * ‖G t‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (G t) j) (norm_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            ((le_abs_self (A t i)).trans ((norm_le_pi_norm (A t) i).trans k)) (norm_nonneg _)
    have z : G 1 = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
      (fun t _ => (hd t).hasDerivWithinAt) (funext fun i => (hg i).2 0 le_rfl)
      bound 1 ⟨zero_le_one,le_rfl⟩
    obtain ⟨b,_,hb⟩ := gen expNegInvGlue expNegInvGlue.contDiff
      (fun _ ht => expNegInvGlue.zero_of_nonpos ht)
    have zi (i : Fin n) : g i 1 = 0 := congrFun z i
    exact (expNegInvGlue.pos_of_pos zero_lt_one).ne' (by simpa [zi] using hb 1)

