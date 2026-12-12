import OMAStatements.S_mo_421716
import Mathlib

-- Problem: mo-421716
-- Upstream: https://mathoverflow.net/questions/421716
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_421716
open Filter Topology

lemma ratio (f g : ℝ → ℝ) (a : ℝ) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (a * f x) x) (h0 : f 0 = 0) (hn : g 0 ≠ 0) :
    Tendsto (fun x => (g x / f x - (x⁻¹ + a / 3 * x)) / x^3)
      (𝓝[≠] 0) (𝓝 (-(a^2 / 45))) := by
  have h : Tendsto (fun x => f x / x) (𝓝[≠] 0) (𝓝 (g 0)) := by
    simpa [h0, div_eq_inv_mul] using (hf 0).tendsto_slope_zero
  have step (u v : ℝ → ℝ) (n : ℕ) (b : ℝ)
      (hu : ∀ x, HasDerivAt u (v x) x) (hz : u 0 = 0)
      (hv : Tendsto (fun x => v x / ((↑n + 1) * x^n)) (𝓝[≠] 0) (𝓝 b)) :
      Tendsto (fun x => u x / x^(n+1)) (𝓝[≠] 0) (𝓝 b) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hu)
      (g' := fun x => (↑n + 1) * x^n) (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ hv
    · simpa using! (hasDerivAt_id' x).pow (n+1)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 0 at hx
      exact mul_ne_zero (by positivity) (pow_ne_zero _ hx)
    · simpa [hz] using (hu 0).continuousAt.continuousWithinAt (s := {(0 : ℝ)}ᶜ) |>.tendsto
    · simpa using! (continuousAt_id.pow (n+1) : ContinuousAt (fun x : ℝ => x^(n+1)) 0).continuousWithinAt (s := {(0 : ℝ)}ᶜ) |>.tendsto
  have h₃ := step (fun x => x * g x - f x) (fun x => a*x*f x) 2 (a/3*g 0)
    (fun x => by
      convert! ((hasDerivAt_id' x).mul (hg x)).sub (hf x) using 1
      ring) (by simp [h0]) (by
        refine (h.const_mul (a/3)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        change x ≠ 0 at hx
        norm_num
        field_simp)
  have h₅ := step (fun x => x*g x - f x - a/3*x^2*f x)
    (fun x => -(a/3)*x*(x*g x - f x)) 4 (-(a/3)/5*(a/3*g 0))
    (fun x => by
      convert! (((hasDerivAt_id' x).mul (hg x)).sub (hf x)).sub
        ((((hasDerivAt_id' x).pow 2).const_mul (a/3)).mul (hf x)) using 1
      norm_num
      ring) (by simp [h0]) (by
        refine (h₃.const_mul (-(a/3)/5)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        change x ≠ 0 at hx
        norm_num
        field_simp)
  have he : -(a/3)/5*(a/3*g 0) / g 0 = -(a^2/45) := by field_simp; ring
  rw [← he]
  refine (h₅.div h hn).congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.eventually_ne hn] with x hx hy
  change x ≠ 0 at hx
  have hf' : f x ≠ 0 := fun e => hy (by simp [e])
  simp only [Pi.div_apply]
  field_simp
  ring

end OMA.Aux_mo_421716
namespace OMA.Aux_mo_421716
lemma recursion (m : ℕ) (c : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    ∃! A : ℕ → Matrix (Fin m) (Fin m) ℝ,
      A 0 = 0 ∧ ∀ k : ℕ, ((k + 3 : ℕ) : ℝ) • A (k + 1) +
        (∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k = 0 := by
  let F : (n : ℕ) → ((j : ℕ) → j < n → Matrix (Fin m) (Fin m) ℝ) →
      Matrix (Fin m) (Fin m) ℝ
    | 0, _ => 0
    | k+1, B => ((↑(k+3 : ℕ) : ℝ)⁻¹) •
        (-(∑ j ∈ Finset.range (k+1), if h : j < k+1 then
          B j h * B (k-j) (by omega) else 0) - c k)
  let A := Nat.strongRec (motive := fun _ => Matrix (Fin m) (Fin m) ℝ) F
  have ha : A 0 = 0 := by unfold A; rw [Nat.strongRec_eq]
  have hs (k : ℕ) : ((k + 3 : ℕ) : ℝ) • A (k + 1) +
        (∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k = 0 := by
    have e : A (k+1) = ((↑(k+3 : ℕ) : ℝ)⁻¹) •
        (-(∑ j ∈ Finset.range (k+1), A j * A (k-j)) - c k) := by
      unfold A
      rw [Nat.strongRec_eq]
      simp only [F]
      congr 3
      exact Finset.sum_congr rfl fun j hj => dif_pos (Finset.mem_range.mp hj)
    rw [e, smul_inv_smul₀ (by positivity : (↑(k+3 : ℕ) : ℝ) ≠ 0)]
    abel
  refine ⟨A, ⟨ha, hs⟩, ?_⟩
  rintro B ⟨hb, ht⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hb.trans ha.symm
    | succ k =>
      have e : (∑ j ∈ Finset.range (k+1), B j * B (k-j)) =
          ∑ j ∈ Finset.range (k+1), A j * A (k-j) := by
        exact Finset.sum_congr rfl fun j hj => by
          rw [ih j (Finset.mem_range.mp hj), ih (k-j) (by omega)]
      have eq := (ht k).trans (hs k).symm
      rw [e] at eq
      exact smul_right_injective _ (by positivity : (↑(k+3 : ℕ) : ℝ) ≠ 0)
        (add_right_cancel (add_right_cancel eq))
end OMA.Aux_mo_421716
open OMA.Aux_mo_421716

theorem OMA.solution : type_of% @OMA.S_mo_421716.main := by
  refine ⟨?_, ?_, recursion, ?_⟩
  · intro m R S T U A B C D E
    constructor
    · rintro ⟨h, i, j, k, l⟩
      have ha : A = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
      subst A
      simp only [zero_mul, mul_zero, add_zero, zero_add] at i j k l
      have hb : B = -(1/3 : ℝ) • R := by
        linear_combination (norm := module) (1/3 : ℝ) • i
      have hc : C = -(1/4 : ℝ) • S := by
        linear_combination (norm := module) (1/4 : ℝ) • j
      subst B C
      simp only [smul_mul_assoc, mul_smul_comm] at k l
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · linear_combination (norm := module) (1/5 : ℝ) • k
      · linear_combination (norm := module) (1/6 : ℝ) • l
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [zero_mul, mul_zero, smul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm]
      repeat' constructor
      all_goals module
  · intro m R S T
    dsimp only
    intro r hr
    constructor
    · intro i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have d := hasDerivAt_id' r
      convert! ((((d.inv hr).mul_const ((1 : Matrix (Fin m) (Fin m) ℝ) i j)).sub
        ((d.mul_const (R i j)).const_mul (1/3))).sub
        (((d.pow 2).mul_const (S i j)).const_mul (1/4))).sub
        ((d.pow 3).mul_const (((1/10 : ℝ) • T + (1/45 : ℝ) • (R*R)) i j)) using 1
      simp [Matrix.smul_apply]
      ring
    · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
  · intro l hl
    dsimp only
    have d (x : ℝ) : HasDerivAt (fun t => l*t) l x := by
      simpa using! (hasDerivAt_id' x).const_mul l
    have f (x : ℝ) : HasDerivAt (fun t => Real.sin (l*t)) (l*Real.cos (l*x)) x := by
      simpa [mul_comm] using! (d x).sin
    have g (x : ℝ) : HasDerivAt (fun t => l*Real.cos (l*t)) (-(l^2)*Real.sin (l*x)) x := by
      convert! ((d x).cos.const_mul l) using 1
      ring
    have F (x : ℝ) : HasDerivAt (fun t => Real.sinh (l*t)) (l*Real.cosh (l*x)) x := by
      simpa [mul_comm] using! (d x).sinh
    have G (x : ℝ) : HasDerivAt (fun t => l*Real.cosh (l*t)) (l^2*Real.sinh (l*x)) x := by
      convert! ((d x).cosh.const_mul l) using 1
      ring
    have e (x : ℝ) : l*(Real.exp (l*x) + Real.exp (-(l*x))) /
        (Real.exp (l*x) - Real.exp (-(l*x))) = l*Real.cosh (l*x) / Real.sinh (l*x) := by
      rw [Real.sinh_eq, Real.cosh_eq, ← mul_div_assoc, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      convert! (g r).div (f r) hr using 1
      field_simp
      ring
    · simpa [neg_div, neg_mul, sub_eq_add_neg, ← pow_mul, show 2*2 = (4 : ℕ) by decide]
        using ratio _ _ _ f g (by simp) (by simp [hl.ne'])
    · intro r hr
      have hn : Real.sinh (l*r) ≠ 0 := by simp [hl.ne', hr]
      convert! (G r).div (F r) hn using 1
      field_simp
      ring
    · simpa [← pow_mul, show 2*2 = (4 : ℕ) by decide]
        using ratio _ _ _ F G (by simp) (by simp [hl.ne'])
