import OMAStatements.S_mo_281490
import Mathlib
-- ID: mo-281490
-- UTC: 2026-12-23T05:33:01Z
-- Source: 0c648fafc9c8784b9cf368a51108b12a54e480f1
-- Model: GPT-6
-- Missing step: control the outward component of Ricci evolution by
-- the singular one-sided estimate below, or find a substitute for it.
open OMA.S_mo_281490 Set

theorem OMA.partial_1 {n : ℕ} {T : ℝ} (hT : 0 < T)
    (g : ℝ → E n → Matrix (Fin n) (Fin n) ℝ)
    (flow : ∀ t ∈ Icc 0 T, ∀ x : E n, ∀ i j : Fin n,
      HasDerivWithinAt (fun s => g s x i j) (-2 * ricci (g t) x i j) (Icc 0 T) t)
    (init : ∀ x, g 0 x = 1)
    (bound : ∀ t ∈ Ioo 0 T, ∀ x i j,
      let e := g t x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j
      e * ((-2 * ricci (g t) x i j) * t - e) ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x, g t x = 1 := by
  intro t ht x
  ext i j
  let e := fun s => g s x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j
  let v := fun s => -2 * ricci (g s) x i j
  have he : ∀ s ∈ Icc 0 T, HasDerivWithinAt e (v s) (Icc 0 T) s :=
    fun s hs => (flow s hs x i j).sub_const _
  have hz : e 0 = 0 := by simp [e, init]
  have hv : v 0 = 0 := by
    have hg : g 0 = fun _ => 1 := funext init
    simp [v, hg, ricci, christoffel, partialDir]
  let q := fun s => e s / s
  have hc : ContinuousOn q (Icc 0 T) := by
    intro s hs
    by_cases h : s = 0
    · subst s
      have hh : ContinuousWithinAt q (Icc 0 T \ {0}) 0 := by
        have heq : slope e 0 = q := by funext a; simp [q, slope_def_field, hz]
        simpa [ContinuousWithinAt, heq, q, hv] using
          (hasDerivWithinAt_iff_tendsto_slope.mp (he 0 hs))
      exact hh.insert.mono (by intro a ha; by_cases h : a = 0; exact Or.inl h; exact Or.inr ⟨ha, h⟩)
    exact (he s hs).continuousWithinAt.div continuousWithinAt_id h
  have hm : AntitoneOn (fun s => q s ^ 2) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hc.pow 2)
      (f' := fun s => 2 * q s ^ (2 - 1 : ℕ) * ((v s * s - e s * 1) / s ^ 2))
    · intro s hs
      rw [interior_Icc] at hs ⊢
      simpa only [Nat.cast_ofNat, q, Pi.div_def, id_eq] using!
        (((he s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self).div
          (hasDerivWithinAt_id s (Ioo 0 T)) hs.1.ne').pow 2
    · intro s hs
      rw [interior_Icc] at hs
      have h : e s * (v s * s - e s) ≤ 0 := bound s hs x i j
      simp only [q, pow_one, mul_one, show 2 - 1 = (1 : ℕ) by decide]
      have hp := hs.1
      field_simp
      nlinarith
  have h := hm (left_mem_Icc.mpr hT.le) ht ht.1
  simp only [q, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  have heq : e t / t = 0 := by nlinarith
  exact sub_eq_zero.mp (show e t = 0 from (div_eq_zero_iff.mp heq).elim id (fun h => h ▸ hz))
