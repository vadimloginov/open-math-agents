import OMAStatements.S_mo_116925
-- ID: mo-116925
-- UTC: 2026-12-26T10:31:08Z
-- SHA: ed275a2c5aa61c31a89086c30f5500de31ef9ec8
-- Model: GPT-6
-- Radial transfer and closure in both directions under the phase map.
-- This does not yet construct roots of arbitrary polynomials.
open OMA.S_mo_116925

theorem OMA.partial_1 {a b : ℂ} (ha : Constructible a) (hb : Constructible b)
    (an : a ≠ 0) (bn : b ≠ 0) (t : ℝ) (ht : ‖(t : ℂ) * a‖ = ‖b‖) :
    Constructible ((t : ℂ) * a) := by
  refine Constructible.inter Constructible.zero ha Constructible.zero hb
    an.symm bn.symm (S := lineThrough 0 a) (T := circleThrough 0 b)
    (.inl rfl) (.inr rfl) ?_ ⟨t, by simp⟩ ?_
  · intro eq
    have h : (0 : ℂ) ∈ lineThrough 0 a := ⟨0, by simp⟩
    rw [eq] at h
    exact bn (norm_eq_zero.mp (by simpa [circleThrough, eq_comm] using h))
  · simpa [circleThrough] using ht

theorem OMA.partial_2 (t : ℝ) (ht : 0 < t) :
    Constructible (t : ℂ) ↔ Constructible (Complex.exp ((t : ℂ) * Complex.I)) := by
  let u := Complex.exp ((t : ℂ) * Complex.I)
  have un : u ≠ 0 := Complex.exp_ne_zero _
  have hu : ‖u‖ = 1 := by simp [u, Complex.norm_exp]
  have tn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hn : ‖(t : ℂ) * u‖ = ‖(t : ℂ)‖ := by rw [norm_mul, hu, mul_one]
  have hs : (t : ℂ) * u ∈ spiral := ⟨t, ht.le, rfl⟩
  constructor
  · intro h
    have hp := Constructible.spiral_inter Constructible.zero h tn.symm
      (S := circleThrough 0 t) (.inr rfl) (by simpa [circleThrough] using hn) hs
    have eq : ((t⁻¹ : ℝ) : ℂ) * ((t : ℂ) * u) = u := by
      rw [Complex.ofReal_inv, inv_mul_cancel_left₀ tn]
    simpa only [eq] using (OMA.partial_1 hp Constructible.one (mul_ne_zero tn un) one_ne_zero
      t⁻¹ (by rw [eq, hu, norm_one]))
  · intro h
    have hp := Constructible.spiral_inter Constructible.zero h un.symm
      (S := lineThrough 0 u) (.inl rfl) ⟨t, by simp⟩ hs
    simpa using OMA.partial_1 Constructible.one hp one_ne_zero (mul_ne_zero tn un)
      t (by rw [hn, mul_one])
