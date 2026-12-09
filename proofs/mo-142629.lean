import OMAStatements.S_mo_142629
import Mathlib

-- Problem: mo-142629
-- Upstream: https://mathoverflow.net/questions/142629
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux142629

open Filter Topology

theorem Icc_range (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

theorem pair_bound (w : ℂ) (hw : 0 < w.re) (k : ℕ) :
    ‖1 / ((2 * k + 1 : ℕ) : ℂ) ^ w - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w‖
      ≤ ‖w‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((2 * k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have hca : ((2 * k + 1 : ℕ) : ℂ) = ((a : ℝ) : ℂ) := by rw [ha]; push_cast; ring
  have hcb : ((2 * k + 2 : ℕ) : ℂ) = ((a + 1 : ℝ) : ℂ) := by rw [ha]; push_cast; ring
  rw [hca, hcb, ← ha]
  have hint : ∫ x in a..(a + 1), (x : ℂ) ^ (-w - 1) =
      (((a + 1 : ℝ) : ℂ) ^ (-w) - (a : ℂ) ^ (-w)) / (-w) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc a (a + 1) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro h; linarith [h.1]
    have hr : (-w - 1) ≠ -1 := by
      intro h; apply hw0; linear_combination -h
    have := integral_cpow (a := a) (b := a + 1) (r := -w - 1) (Or.inr ⟨hr, h0⟩)
    rw [this]
    congr 2 <;> ring_nf
  have heq : 1 / (a : ℂ) ^ w - 1 / ((a + 1 : ℝ) : ℂ) ^ w =
      w * ∫ x in a..(a + 1), (x : ℂ) ^ (-w - 1) := by
    rw [hint, Complex.cpow_neg, Complex.cpow_neg]
    field_simp
    ring
  rw [heq, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (f := fun x : ℝ => (x : ℂ) ^ (-w - 1)) (C := a ^ (-(w.re + 1))) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have : (-w - 1).re = -(w.re + 1) := by simp; ring
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos hapos hx.1.le (by linarith))
  simpa using hb

theorem eta_conv (w : ℂ) (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (n + 1) / (n : ℂ) ^ w) atTop
      (𝓝 (∑' k : ℕ, (1 / ((2 * k + 1 : ℕ) : ℂ) ^ w - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w))) := by
  have hsum : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ w - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w) := by
    apply Summable.of_norm_bounded _ (pair_bound w hw)
    apply Summable.mul_left
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(w.re + 1))) :=
      Real.summable_nat_rpow.2 (by linarith)
    exact h1.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun x y h => by simpa using h)
  have hT := hsum.hasSum.tendsto_sum_nat
  have heven : ∀ K : ℕ, ∑ n ∈ Finset.Icc 1 (2 * K), (-1 : ℂ) ^ (n + 1) / (n : ℂ) ^ w =
      ∑ k ∈ Finset.range K, (1 / ((2 * k + 1 : ℕ) : ℂ) ^ w - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
      have e1 : (-1 : ℂ) ^ (2 * K + 1 + 1) = 1 := by
        rw [show 2 * K + 1 + 1 = 2 * (K + 1) by ring, pow_mul]; simp
      have e2 : (-1 : ℂ) ^ (2 * K + 1 + 1 + 1) = -1 := by
        rw [pow_succ, e1]; simp
      rw [e1, e2]
      ring
  have hd : ∀ N : ℕ, ‖(∑ n ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (n + 1) / (n : ℂ) ^ w) -
      ∑ n ∈ Finset.Icc 1 (2 * (N / 2)), (-1 : ℂ) ^ (n + 1) / (n : ℂ) ^ w‖
        ≤ (N : ℝ) ^ (-w.re) := by
    intro N
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · rw [Nat.mul_div_cancel_left m (by norm_num), sub_self, norm_zero]
      positivity
    · rw [show (2 * m + 1) / 2 = m by omega, Finset.sum_Icc_succ_top (by omega),
        add_sub_cancel_left, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _), Real.rpow_neg (by positivity),
        one_div]
  have hz : Tendsto (fun N : ℕ => (N : ℝ) ^ (-w.re)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop
  have hdiff := squeeze_zero_norm hd hz
  have hhalf : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩
  have hE := (hT.comp hhalf).add hdiff
  simp only [add_zero] at hE
  refine hE.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [← heven]
  ring

theorem eta_zeta (w : ℂ) (hw : 1 < w.re) :
    ∑' k : ℕ, (1 / ((2 * k + 1 : ℕ) : ℂ) ^ w - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w)
      = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
  have hf : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ w) :=
    (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hw)
  have hz : riemannZeta w = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ w := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
    congr 1; ext n; push_cast; rfl
  have he : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ w) :=
    hf.comp_injective (i := fun k : ℕ => 2 * k) (fun x y h => by simpa using h)
  have ho : Summable (fun k : ℕ => 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w) :=
    hf.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun x y h => by simpa using h)
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ w) he ho
  have hodd : ∀ k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w
      = (2 : ℂ) ^ (-w) * (1 / ((k + 1 : ℕ) : ℂ) ^ w) := by
    intro k
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
      Complex.cpow_neg]
    simp only [Nat.cast_ofNat]
    field_simp
  have ho2 : ∑' k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℂ) ^ w = (2 : ℂ) ^ (-w) * riemannZeta w := by
    rw [hz, ← tsum_mul_left]
    exact tsum_congr hodd
  have h2 : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
    rw [show (1 : ℂ) - w = 1 + -w by ring, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [he.tsum_sub ho, h2, ho2]
  have h3 : ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℂ) ^ w = riemannZeta w - (2 : ℂ) ^ (-w) * riemannZeta w := by
    rw [← ho2, hz]
    rw [← hsplit]
    ring
  rw [h3]
  ring

theorem sandwich (σ : ℝ) (H : ℕ → ℝ) (h1 : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ σ ≤ H n)
    (h2 : ∀ n : ℕ, H n ≤ 3 * (((n : ℝ) + 1) / ((n : ℝ) + 1) ^ σ)) : Summable H ↔ 2 < σ := by
  have hrw : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ σ = ((n + 1 : ℕ) : ℝ) ^ (1 - σ) := by
    intro n
    have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_sub hp, Real.rpow_one]
    push_cast; rfl
  have base : Summable (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ σ) ↔ 2 < σ := by
    simp only [hrw]
    rw [summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (1 - σ)), Real.summable_nat_rpow]
    constructor <;> intro h <;> linarith
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ σ := by
    intro n; positivity
  rw [← base]
  constructor
  · intro h
    exact Summable.of_nonneg_of_le hnn h1 h
  · intro h
    exact Summable.of_nonneg_of_le (fun n => le_trans (hnn n) (h1 n)) h2 (h.mul_left 3)

theorem N1 (s : ℂ) (n : ℕ) :
    ‖(-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n + 1 : ℕ) : ℂ)) / ((n + 1 : ℕ) : ℂ) ^ s‖
      = (2 * (n : ℝ) + 3) / ((n : ℝ) + 1) ^ s.re := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  have : (1 + 2 * ((n + 1 : ℕ) : ℂ)) = ((2 * n + 3 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_natCast]
  push_cast; rfl

theorem N2 (s : ℂ) (n : ℕ) :
    ‖(-1 : ℂ) ^ (n + 1) * (1 + 2 * (n : ℂ)) / ((n : ℂ) + 1) ^ s‖
      = (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) ^ s.re := by
  have h0 : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [h0, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  have : (1 + 2 * (n : ℂ)) = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_natCast]
  push_cast; rfl

theorem term1 (s : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n + 1 : ℕ) : ℂ)) / ((n + 1 : ℕ) : ℂ) ^ s
      = (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s
        - 2 * ((-1 : ℂ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℂ) ^ (s - 1)) := by
  have hm : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hX : ((n + 1 : ℕ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  rw [Complex.cpow_sub _ _ hm, Complex.cpow_one]
  field_simp
  ring

theorem term2 (s : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ (n + 1) * (1 + 2 * (n : ℂ)) / ((n : ℂ) + 1) ^ s
      = -((-1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s)
        - 2 * ((-1 : ℂ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℂ) ^ (s - 1)) := by
  have hm : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hX : ((n + 1 : ℕ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have h0 : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [Complex.cpow_sub _ _ hm, Complex.cpow_one, h0]
  have h1 : (1 + 2 * (n : ℂ)) = 2 * ((n + 1 : ℕ) : ℂ) - 1 := by push_cast; ring
  rw [h1]
  field_simp
  ring

end OMA.Aux142629

open Filter Topology OMA.Aux142629 in
theorem OMA.solution : type_of% @OMA.S_mo_142629.main := by
  intro s hs
  have hw : 0 < (s - 1).re := by simp; linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have hs1' : 1 - s ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  have hE := eta_conv (s - 1) hw
  have hE' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℂ) ^ (s - 1)) atTop
      (𝓝 (∑' k : ℕ, (1 / ((2 * k + 1 : ℕ) : ℂ) ^ (s - 1) - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ (s - 1)))) := by
    refine hE.congr fun N => ?_
    rw [Icc_range]
  have hu : Summable (fun n : ℕ => (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) := by
    have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) :=
      (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
    refine Summable.of_norm_bounded h1.norm fun n => ?_
    rw [norm_div, norm_div, norm_pow, norm_neg, norm_one, one_pow]
  have hS := hu.hasSum.tendsto_sum_nat
  have hZ : 2 < s.re → (∑' k : ℕ, (1 / ((2 * k + 1 : ℕ) : ℂ) ^ (s - 1) - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ (s - 1)))
      = (1 - (2 : ℂ) ^ (2 - s)) * riemannZeta (s - 1) := by
    intro h2
    have := eta_zeta (s - 1) (by simp; linarith)
    rw [this, show (1 : ℂ) - (s - 1) = 2 - s by ring]
  obtain ⟨E, hEdef⟩ : ∃ E : ℂ, E = (∑' k : ℕ, (1 / ((2 * k + 1 : ℕ) : ℂ) ^ (s - 1) - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ (s - 1))) := ⟨_, rfl⟩
  rw [← hEdef] at hE hE' hZ
  obtain ⟨S0, hSdef⟩ : ∃ S0 : ℂ, S0 = (∑' b : ℕ, (-1 : ℂ) ^ (b + 1) / ((b + 1 : ℕ) : ℂ) ^ s) := ⟨_, rfl⟩
  rw [← hSdef] at hS
  refine ⟨S0 - 2 * E, -S0 - 2 * E, E, ?_, ?_, hE, ?_, hZ, ?_, ?_⟩
  · have := hS.sub (hE'.const_mul 2)
    refine this.congr fun N => ?_
    rw [Icc_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun n _ => term1 s n).symm
  · have := hS.neg.sub (hE'.const_mul 2)
    refine this.congr fun N => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun n _ => term2 s n).symm
  · field_simp
    ring
  · rw [← summable_nat_add_iff 1]
    simp only [N1]
    apply sandwich
    · intro n
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro n
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · simp only [N2]
    apply sandwich
    · intro n
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro n
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
