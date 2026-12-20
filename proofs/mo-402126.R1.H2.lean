import OMAReductions.R_mo_402126_R1
import Mathlib

-- Step mo-402126.R1.H2: hypothesis H2 of reduction mo-402126.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory
open S_mo_402126 (Plane outwardDirection starVelocity starPosition guardianPosition canReunite)
open scoped Interval


namespace OMA.AuxStep
open S_mo_402126

noncomputable def proj {n : ℕ} (i : Fin n) : Plane →L[ℝ] ℝ :=
  (outwardDirection i).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (outwardDirection i).2 • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma formula {n : ℕ} (i : Fin n) (p : Plane) :
    proj i p = (outwardDirection i).1 * p.1 + (outwardDirection i).2 * p.2 := rfl

lemma unitDir {n : ℕ} (i : Fin n) : proj i (outwardDirection i) = 1 := by
  rw [formula]
  simp only [outwardDirection, ← sq]
  exact Real.cos_sq_add_sin_sq _

lemma cancel {n : ℕ} (hn : 1 < n) (p : Plane) : ∑ i : Fin n, proj i p = 0 := by
  have hz : ∑ i : Fin n, Complex.exp
      (↑(2 * Real.pi * (i.val : ℝ) / (n : ℝ)) * Complex.I) = 0 := by
    refine Eq.trans ?_ ((Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero hn)
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [Complex.re_sum, Complex.im_sum, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.zero_re, Complex.zero_im] at hr hi
  simp only [formula, outwardDirection, Finset.sum_add_distrib, ← Finset.sum_mul,
    hr, hi, zero_mul, add_zero]

lemma bound {n : ℕ} (i : Fin n) (v : Plane) (g : ℝ) (hg : 0 ≤ g)
    (hv : v.1^2 + v.2^2 = g^2) : -g ≤ proj i v := by
  have hu := unitDir i
  rw [formula] at hu ⊢
  generalize outwardDirection i = d at *
  have h : (d.1 * v.1 + d.2 * v.2)^2 ≤ g^2 := by
    nlinarith [sq_nonneg (d.1 * v.2 - d.2 * v.1),
      congrArg (fun x : ℝ => x * (v.1^2 + v.2^2)) hu]
  nlinarith

end OMA.AuxStep

open OMA.AuxStep OMA.S_mo_402126 MeasureTheory in
theorem OMA.solution : OMA.R_mo_402126_R1.H2 := by
  intro n hn g h
  obtain ⟨hg, T, v, c, hT, _, hs, hv, _, p, hp⟩ := h
  by_contra! hsmall
  let f := fun (i : Fin n) (t : ℝ) => proj i (starVelocity v c i t)
  have hf (i : Fin n) : IntervalIntegrable (f i) volume 0 T :=
    ⟨(proj i).integrable_comp (hs i).1, (proj i).integrable_comp (hs i).2⟩
  have hsum : IntervalIntegrable (fun t => ∑ i, f i t) volume 0 T := by
    convert! IntervalIntegrable.sum Finset.univ
      (f := f) (fun i _ => hf i) using 1
    funext t
    exact (Finset.sum_apply _ _ _).symm
  have hpos : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Icc 0 T)]
      (fun t => ∑ i, f i t) := by
    filter_upwards [hv] with t ht
    cases hc : c t with
    | none =>
      simp [f, starVelocity, hc, unitDir]
    | some j =>
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have he : ∑ i ∈ Finset.univ.erase j, f i t = (n : ℝ) - 1 := by
        calc
          _ = ∑ _i ∈ (Finset.univ.erase j), (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [f, starVelocity, hc, (Finset.mem_erase.mp hi).1.symm, unitDir]
          _ = _ := by
            simp [Finset.card_erase_of_mem, Nat.cast_sub (show 1 ≤ n by omega)]
      rw [he]
      have hj : f j t = proj j (v t) := by simp [f, starVelocity, hc]
      rw [hj]
      linarith [bound j (v t) g hg ht]
  have hnon := intervalIntegral.integral_mono_ae_restrict hT.le
    (intervalIntegrable_const) hsum hpos
  have he (i : Fin n) : (∫ t in (0 : ℝ)..T, f i t) = proj i p - 1 := by
    rw [← hp i, starPosition, map_add, unitDir]
    change (∫ t in (0 : ℝ)..T, proj i (starVelocity v c i t)) = _
    rw [(proj i).intervalIntegral_comp_comm (hs i)]
    ring
  rw [intervalIntegral.integral_finsetSum (f := f) (fun i _ => hf i)] at hnon
  simp only [he, Finset.sum_sub_distrib, cancel (show 1 < n by omega),
    intervalIntegral.integral_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hnon
  linarith
