import OMAStatements.S_mo_288976
import Mathlib
-- ID: mo-288976
-- UTC: 2026-12-22T21:29:16Z
-- Source: f2b8f39c244f19133f8aba1648c361bbc5f7a24f
-- Model: GPT-6
-- Missing: summability of the height-weighted zero series, e.g. via zero density.
open OMA.S_mo_288976

theorem OMA.partial_1 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : ℂ → ℝ) (hw : Summable w) (hn : ∀ z, 0 ≤ w z)
    (hz : ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 → 0 < z.re → z.re < 1 →
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ) *
        ((max 1 |z.im|) ^ (z.re - 1) / ‖z‖) ≤ w z) :
    ∀ a : ℝ, a ≤ 1 → ∀ X : ℝ, 2 ≤ X → absSum χ X (X ^ a) ≤ (∑' z, w z) * X := by
  intro a ha X hX
  have hx : 0 < X := by linarith
  let f := fun z : ℂ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ) *
    ‖(X : ℂ) ^ z / z‖
  let s := zerosUpTo χ (X ^ a)
  change (∑ᶠ z ∈ s, f z) ≤ _
  by_cases h : (s ∩ Function.support f).Finite
  · rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.sum_le_tsum h.toFinset
      (fun z _ => hn z)) hx.le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z hz'
    obtain ⟨he, hp, hl, ht⟩ := (h.mem_toFinset.mp hz').1
    have hm : max 1 |z.im| ≤ X := max_le (by linarith)
      (ht.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (x := X) (by linarith) ha))
    have hb := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < max 1 |z.im|) hm
      (by linarith : z.re - 1 ≤ 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hz z he hp hl) hx.le)
    unfold f
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx,
        show X ^ z.re = X ^ (z.re - 1) * X by
          rw [Real.rpow_sub hx, Real.rpow_one, div_mul_cancel₀ _ hx.ne']]
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (norm_nonneg z))
        (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt (DirichletCharacter.LFunction χ) z))) hx.le using 1
    ring
  · rw [finsum_mem_eq_zero_of_infinite h]
    exact mul_nonneg (tsum_nonneg hn) hx.le
