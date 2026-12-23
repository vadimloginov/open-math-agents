import OMAStatements.S_mo_330957
import Mathlib

-- ID: mo-330957
-- UTC: 2026-12-23T16:09:16Z
-- Source: f08375248bc516d48ac65ab0622820cb107592b1
-- Model: unknown
-- It remains to prove a positive limiting mean for the sums of zeta residues
-- indexed by the square root of the discriminant.

open NumberField NumberField.InfinitePlace OMA.S_mo_330957 Filter Topology Finset Asymptotics

theorem OMA.partial_1 (K : EmbeddedNumberField) (m : ℕ) (hm : 0 < m)
    (h : IsCyclicCubic K ∧ discr K.1 = (m : ℤ) ^ 2) :
    hR K = (m : ℝ) / 4 * dedekindZeta_residue K.1 := by
  have : IsGalois ℚ K.1 := h.1.2.1
  have ho : Odd (Module.finrank ℚ K.1) := by rw [h.1.1]; decide
  have hu := IsUnramifiedAtInfinitePlaces_of_odd_finrank ho
  have : IsTotallyReal K.1 := by
    constructor
    intro w
    exact (isUnramified_iff.mp (hu.1 w)).resolve_right
      (not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal _))
  rw [hR, dedekindZeta_residue_def, IsTotallyReal.nrComplexPlaces_eq_zero,
    ← IsTotallyReal.finrank, h.1.1, Units.torsionOrder_eq_two_of_odd_finrank ho, h.2]
  push_cast
  rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hn : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem OMA.partial_2 (a : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < m → a m =
      ∑ᶠ (K : EmbeddedNumberField) (_ : IsCyclicCubic K ∧ discr K.1 = (m : ℤ) ^ 2),
        dedekindZeta_residue K.1)
    (c : ℝ) (hc : 0 < c)
    (hl : Tendsto (fun n : ℕ => (∑ m ∈ Icc 1 n, a m) / (n : ℝ)) atTop (𝓝 c)) :
    0 < c / 8 ∧ Tendsto (fun X : ℝ => S X / X ^ 2) atTop (𝓝 (c / 8)) := by
  refine ⟨by positivity, ?_⟩
  let A (n : ℕ) := ∑ m ∈ Icc 1 n, a m
  let E (n : ℕ) := A n - (n : ℝ) * c
  let W (n : ℕ) := ∑ m ∈ Icc 1 n, (m : ℝ) / 4 * a m
  have hw (X : ℝ) : S X = W ⌊X⌋₊ := by
    unfold S W
    refine sum_congr rfl fun m hm => ?_
    have hp : 0 < m := (mem_Icc.mp hm).1
    rw [ha m hp, mul_finsum]
    refine finsum_congr fun K => ?_
    by_cases h : IsCyclicCubic K ∧ discr K.1 = (m : ℤ) ^ 2
    · simp [h, OMA.partial_1 K m hp h]
    · simp [h]
  have ident (n : ℕ) :
      W n = (n : ℝ) * (n + 1 : ℝ) * c / 8 +
        ((n : ℝ) * E n - ∑ i ∈ range n, E i) / 4 := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have hw' : W (n+1) = W n + (↑(n+1 : ℕ) : ℝ) / 4 * a (n+1) :=
        sum_Icc_succ_top (by omega) _
      have he' : E (n+1) = E n + a (n+1) - c := by
        unfold E A
        rw [sum_Icc_succ_top (by omega)]
        push_cast
        ring
      rw [hw', ih, he', sum_range_succ]
      push_cast
      ring
  have he : E =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply (isLittleO_iff_tendsto (by intro n hn; simp at hn; simp [hn, E, A])).2
    apply (tendsto_sub_nhds_zero_iff.mpr hl).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    change A n / n - c = E n / n
    unfold E
    field_simp
  have sqsum (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℝ) + 1) = (n : ℝ)^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hb : (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => 2 * (n : ℝ) + 1) := by
    apply isBigO_of_le
    intro n
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      abs_of_nonneg (show 0 ≤ 2 * (n : ℝ) + 1 by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := ((he.trans_isBigO hb).sum_range (by intro n; dsimp; positivity)
    (by simp_rw [sqsum]; exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
  simp_rw [sqsum] at hs
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hlim : Tendsto (fun n : ℕ => W n / (n : ℝ)^2) atTop (𝓝 (c / 8)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hi).mul_const (c / 8)).add
      ((he.tendsto_div_nhds_zero.sub hs).div_const 4)
    simp only [add_zero, one_mul, sub_zero, zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [ident]
    field_simp
  have h := (hlim.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    ((tendsto_nat_floor_div_atTop (R := ℝ)).pow 2)
  rw [one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hn : (⌊x⌋₊ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)).ne'
  simp only [Function.comp_apply, hw, div_pow]
  field_simp

