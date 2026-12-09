import OMAStatements.S_mo_232308
import Mathlib

-- Problem: mo-232308
-- Upstream: https://mathoverflow.net/questions/232308
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux232308

theorem chi_mul_sq {p : ℕ} [Fact p.Prime] (a w : ZMod p) (hw : w ≠ 0) :
    quadraticChar (ZMod p) (a * w ^ 2) = quadraticChar (ZMod p) a := by
  rw [map_mul, map_pow, quadraticChar_sq_one hw, mul_one]

theorem key {p : ℕ} [Fact p.Prime] (r s : ZMod p) (hrs : r ≠ s) (hr0 : r ≠ 0) (hr4 : r ≠ 4)
    (_hs0 : s ≠ 0) (hs4 : s ≠ 4) :
    ∑ y : ZMod p, quadraticChar (ZMod p) y * quadraticChar (ZMod p) (1 - y) *
        quadraticChar (ZMod p) (1 - s * (4 - r) / (r * (4 - s)) * y) =
      quadraticChar (ZMod p) (r * (s - 4)) *
        (∑ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) (t - 4) *
          quadraticChar (ZMod p) ((t - r) * (t - s)) + 1) := by
  have h4r : (4 : ZMod p) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr4)
  have h4s : (4 : ZMod p) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs4)
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  obtain ⟨k, hk⟩ : ∃ k : ZMod p, k = (4 - s) / (4 - r) := ⟨_, rfl⟩
  have hk0 : k ≠ 0 := by rw [hk]; exact div_ne_zero h4s h4r
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  rw [← Finset.sum_erase Finset.univ (a := s) (by simp)]
  rw [mul_add, mul_one, add_comm, Finset.mul_sum]
  congr 1
  · symm
    apply Finset.sum_nbij' (fun t => k * (t - r) / (t - s)) (fun y => (s * y - k * r) / (y - k))
    · intro t ht
      have hts : t - s ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      rw [div_eq_iff hts] at h
      exact hrs (sub_right_injective (mul_left_cancel₀ hk0 h))
    · intro y hy
      have hyk : y - k ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hy)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      rw [div_eq_iff hyk] at h
      have : k * r = k * s := by linear_combination -h
      exact hrs (mul_left_cancel₀ hk0 this)
    · intro t ht
      have hts : t - s ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht)
      have h1 : k * (t - r) / (t - s) - k = k * (s - r) / (t - s) := by field_simp; ring
      have hsr : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
      show (s * (k * (t - r) / (t - s)) - k * r) / (k * (t - r) / (t - s) - k) = t
      rw [h1]; field_simp; ring
    · intro y hy
      have hyk : y - k ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hy)
      have h1 : (s * y - k * r) / (y - k) - s = k * (s - r) / (y - k) := by field_simp; ring
      have hsr : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
      show k * ((s * y - k * r) / (y - k) - r) / ((s * y - k * r) / (y - k) - s) = y
      rw [h1]; field_simp; ring
    · intro t ht
      have hts : t - s ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht)
      have hw : (r - s) / ((4 - r) * (t - s) ^ 2 * r) ≠ 0 :=
        div_ne_zero hrs' (mul_ne_zero (mul_ne_zero h4r (pow_ne_zero 2 hts)) hr0)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        ← chi_mul_sq (r * (s - 4) * (t * (t - 4) * ((t - r) * (t - s)))) _ hw]
      congr 1
      rw [hk]; field_simp; ring
  · have hw : (r - s) / ((4 - r) * r) ≠ 0 := div_ne_zero hrs' (mul_ne_zero h4r hr0)
    rw [← map_mul, ← map_mul, ← chi_mul_sq (r * (s - 4)) _ hw]
    congr 1
    rw [hk]; field_simp; ring

end OMA.Aux232308

theorem OMA.solution : type_of% @OMA.S_mo_232308.main := by
  intro p _ hp A B C r s hA hrs hr0 hr4 hs0 hs4 hB hC
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hL : (∑ t ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) t * quadraticChar (ZMod p) (t - 4) *
          quadraticChar (ZMod p) (A * t ^ 2 + B * t + C)) =
      quadraticChar (ZMod p) A * ∑ t : ZMod p, quadraticChar (ZMod p) t *
        quadraticChar (ZMod p) (t - 4) * quadraticChar (ZMod p) ((t - r) * (t - s)) := by
    rw [Finset.sum_erase _ (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : A * t ^ 2 + B * t + C = A * ((t - r) * (t - s)) := by subst hB hC; ring
    rw [this, map_mul]; ring
  have hR : (∑ y ∈ Finset.univ.erase (0 : ZMod p),
      (quadraticChar (ZMod p) y : ℚ) * (quadraticChar (ZMod p) (1 - y) : ℚ) *
        (quadraticChar (ZMod p) (1 - s * (4 - r) / (r * (4 - s)) * y) : ℚ)) =
      ((quadraticChar (ZMod p) (r * (s - 4)) *
        (∑ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) (t - 4) *
          quadraticChar (ZMod p) ((t - r) * (t - s)) + 1) : ℤ) : ℚ) := by
    rw [← OMA.Aux232308.key r s hrs hr0 hr4 hs0 hs4, Finset.sum_erase _ (by simp)]
    push_cast; rfl
  have c2 : (quadraticChar (ZMod p) (r * (s - 4)) : ℚ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (mul_ne_zero hr0 (sub_ne_zero.mpr hs4))
  have e2 : (quadraticChar (ZMod p) (-1) : ℚ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero (α := ZMod p)))
  unfold OMA.S_mo_232308.gaussF
  rw [hL, hR]
  push_cast
  generalize (quadraticChar (ZMod p) (r * (s - 4)) : ℚ) = c at *
  generalize (quadraticChar (ZMod p) (-1) : ℚ) = e at *
  generalize (quadraticChar (ZMod p) A : ℚ) = a at *
  generalize (∑ t : ZMod p, (quadraticChar (ZMod p) t : ℚ) * (quadraticChar (ZMod p) (t - 4) : ℚ) *
    (quadraticChar (ZMod p) ((t - r) * (t - s)) : ℚ)) = S at *
  field_simp
  linear_combination (-(a * (S + 1) * e ^ 2)) * c2 - a * (S + 1) * e2
