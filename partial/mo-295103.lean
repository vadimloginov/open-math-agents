import OMAStatements.S_mo_295103
import Mathlib
-- ID: mo-295103
-- UTC: 2026-12-25T21:07:19Z
-- SHA: 66133fdf2542e894b9f2490854d1f8662e0ff349
-- Model: GPT-6
-- Products of two transverse integer shears suffice for non-elementarity.
-- Still needed: a surface realizing such matrices with discrete Veech
-- group and an open arc omitted by the full limit set.
open OMA.S_mo_295103 Set Filter Topology Complex

theorem OMA.partial_1 (Γ : Set Mat) (b : ℝ) (hb : b ≠ 0)
    (h : ∀ (m n : ℕ), !![1 + (m:ℝ)*b*n, (m:ℝ)*b; (n:ℝ), 1] ∈ Γ) :
    (limitSet Γ).Infinite := by
  let f (x : ℝ) := ((x:ℂ)-I)/(x+I)
  have dn (x : ℝ) : (x:ℂ)+I ≠ 0 := by
    intro e
    simpa using congrArg Complex.im e
  have inj : Function.Injective f := by
    intro x y e
    have a := (div_eq_div_iff (dn x) (dn y)).mp e
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (show (2:ℂ)*I ≠ 0 by simp)
    linear_combination a
  apply (Set.infinite_range_of_injective (f := fun m : ℕ => f (m*b))
    (fun m n e => Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hb (inj e)))).mono
  rintro _ ⟨m,rfl⟩
  let x : ℝ := m*b
  change f x ∈ limitSet Γ
  constructor
  · change ‖((x:ℂ)-I)/(x+I)‖ = 1
    rw [norm_div, ← show star ((x:ℂ)+I) = x-I by simp [sub_eq_add_neg],
      norm_star, div_self (norm_ne_zero_iff.mpr (dn x))]
  · let d (n : ℕ) := (n:ℂ)*I+1
    have nz (n : ℕ) : d n ≠ 0 := by
      intro e
      simpa [d] using congrArg Complex.re e
    have td : Tendsto d atTop (Bornology.cobounded ℂ) := by
      apply tendsto_norm_atTop_iff_cobounded.mp
      apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
      intro n
      simpa [d] using Complex.im_le_norm (d n)
    have tz := tendsto_const_nhds (x := (x:ℂ)) |>.add
      ((tendsto_const_nhds (x := I)).mul (tendsto_inv₀_cobounded.comp td))
    simp only [mul_zero, add_zero, Function.comp_def] at tz
    apply mem_closure_of_tendsto ((tz.sub (tendsto_const_nhds (x := I))).div
      (tz.add (tendsto_const_nhds (x := I))) (dn x))
    filter_upwards with n
    refine ⟨_, h m n, ?_⟩
    simp [diskImage, d, x]
    have hn := nz n
    unfold d at hn
    congr 2 <;> field_simp <;> ring
