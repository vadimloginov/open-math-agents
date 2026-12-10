import OMAStatements.S_mo_331734
import Mathlib

-- Problem: mo-331734
-- Upstream: https://mathoverflow.net/questions/331734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_331734

open PowerSeries

theorem key {k : Type} [Field k] (a : k) (ha : a ≠ 0) (d : ℕ) :
    ((X + C a : k⟦X⟧) ^ (d + 1))⁻¹ =
      mk (fun n => (-a⁻¹) ^ n * ((d + n).choose d : k) * (a⁻¹) ^ (d + 1)) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [ha])]
  have h := congrArg (rescale (-a⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one (S := k) (d := d))
  rw [map_mul, map_pow, map_sub, rescale_mk, rescale_X, map_one] at h
  have e1 : (X + C a : k⟦X⟧) = C a * (1 - C (-a⁻¹) * X) := by
    have h1 : (C a : k⟦X⟧) * C a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    rw [map_neg]
    linear_combination (-(X : k⟦X⟧)) * h1
  have e2 : (mk (fun n => (-a⁻¹) ^ n * ((d + n).choose d : k) * (a⁻¹) ^ (d + 1)) : k⟦X⟧) =
      C ((a⁻¹) ^ (d + 1)) * mk (fun n => (-a⁻¹) ^ n * ((d + n).choose d : k)) := by
    ext n
    rw [coeff_C_mul, coeff_mk, coeff_mk]
    ring
  have h2 : (C ((a⁻¹) ^ (d + 1)) : k⟦X⟧) * C (a ^ (d + 1)) = 1 := by
    rw [← map_mul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, map_one]
  rw [e1, e2, mul_pow, ← map_pow]
  linear_combination h + (mk (fun n => (-a⁻¹) ^ n * ((d + n).choose d : k)) *
    (1 - C (-a⁻¹) * X) ^ (d + 1)) * h2

theorem dvdlem (p : ℕ) (hp : p.Prime) (d m : ℕ) (hd : d < p) (hm : m < p) :
    p ∣ (d + m).choose d ↔ p ≤ d + m := by
  have h := Nat.add_choose_mul_factorial_mul_factorial d m
  rw [Nat.choose_symm_add]
  rw [← hp.dvd_factorial, ← h, hp.dvd_mul, hp.dvd_mul, hp.dvd_factorial, hp.dvd_factorial]
  constructor
  · intro h; exact Or.inl (Or.inl h)
  · rintro ((h | h) | h)
    · exact h
    · omega
    · omega

theorem zero_iff {k : Type} [Field k] (p : ℕ) (hp : p.Prime) [CharP k p] (a : k) (ha : a ≠ 0)
    (d m : ℕ) (hd : d < p) (hm : m < p) :
    coeff m (((X + C a : k⟦X⟧) ^ (d + 1))⁻¹) = 0 ↔ p ≤ d + m := by
  rw [key a ha d, coeff_mk]
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha
  constructor
  · intro h
    have hc : (((d + m).choose d : ℕ) : k) = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h (pow_ne_zero _ (neg_ne_zero.mpr hinv))
        · exact h
      · exact absurd h (pow_ne_zero _ hinv)
    rw [CharP.cast_eq_zero_iff k p] at hc
    exact (dvdlem p hp d m hd hm).mp hc
  · intro h
    have hc : (((d + m).choose d : ℕ) : k) = 0 :=
      (CharP.cast_eq_zero_iff k p _).mpr ((dvdlem p hp d m hd hm).mpr h)
    rw [hc]
    ring

theorem r1 {k : Type} [Field k] (x y w : k) :
    coeff 1 ((mk (fun n => (-x) ^ n * ((1 + n).choose 1 : k) * x ^ 2) : k⟦X⟧) *
      (mk (fun n => (-y) ^ n * ((1 + n).choose 1 : k) * y ^ 2) *
        mk (fun n => (-w) ^ n * ((3 + n).choose 3 : k) * w ^ 4))) =
      -(x ^ 2 * y ^ 2 * w ^ 4) * (2 * x + 2 * y + 4 * w) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, coeff_mk]
  norm_num [Nat.choose]
  ring

theorem r3 {k : Type} [Field k] (x y z : k) :
    coeff 3 ((mk (fun n => (-x) ^ n * ((1 + n).choose 1 : k) * x ^ 2) : k⟦X⟧) *
      (mk (fun n => (-y) ^ n * ((1 + n).choose 1 : k) * y ^ 2) *
        mk (fun n => (-z) ^ n * ((1 + n).choose 1 : k) * z ^ 2))) =
      -(x ^ 2 * y ^ 2 * z ^ 2) * (4 * (x ^ 3 + y ^ 3 + z ^ 3) +
        6 * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) +
        8 * x * y * z) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, coeff_mk]
  norm_num [Nat.choose]
  ring

theorem cancel {k : Type} [Field k] (x y w s : k) (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) (n : ℕ)
    (h : -(x ^ 2 * y ^ 2 * w ^ n) * s = 0) : s = 0 :=
  (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ hw)))

end OMA.Aux_mo_331734

open PowerSeries OMA.Aux_mo_331734 OMA.S_mo_331734 in
theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro p hp k _ _ _
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨d0, hd0⟩ : ∃ d, e 0 = d + 1 := ⟨e 0 - 1, by have := (he 0).1; omega⟩
    obtain ⟨d1, hd1⟩ : ∃ d, e 1 = d + 1 := ⟨e 1 - 1, by have := (he 1).1; omega⟩
    have l0 := (he 0).2
    have l1 := (he 1).2
    have q0 : ∀ P : Fin 2 → k, res e P 0 =
        coeff d0 (((X + C (P 0 - P 1) : k⟦X⟧) ^ (d1 + 1))⁻¹) := by
      intro P
      unfold res
      rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.prod_singleton, hd0, hd1]
      rfl
    have q1 : ∀ P : Fin 2 → k, res e P 1 =
        coeff d1 (((X + C (P 1 - P 0) : k⟦X⟧) ^ (d0 + 1))⁻¹) := by
      intro P
      unfold res
      rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton, hd0, hd1]
      rfl
    constructor
    · rintro ⟨P, hP, h⟩
      have ha : P 0 - P 1 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hP h) (by decide))
      have h0 := h 0
      rw [q0, zero_iff p hp _ ha d1 d0 (by omega) (by omega)] at h0
      omega
    · intro h
      refine ⟨![0, 1], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · intro j
        fin_cases j
        · show res e ![0, 1] 0 = 0
          rw [q0, zero_iff p hp _ (by simp) d1 d0 (by omega) (by omega)]
          omega
        · show res e ![0, 1] 1 = 0
          rw [q1, zero_iff p hp _ (by simp) d0 d1 (by omega) (by omega)]
          omega
  · intro h5
    subst h5
    refine ⟨by norm_num, ?_⟩
    rintro ⟨P, hP, h⟩
    have hne : ∀ i j, i ≠ j → P i - P j ≠ 0 :=
      fun i j hij => sub_ne_zero.mpr (fun h => hij (hP h))
    have hni : ∀ i j, i ≠ j → (P i - P j)⁻¹ ≠ 0 := fun i j hij => inv_ne_zero (hne i j hij)
    have k2 : ∀ a : k, a ≠ 0 → ((X + C a : k⟦X⟧) ^ 2)⁻¹ =
        mk (fun n => (-a⁻¹) ^ n * ((1 + n).choose 1 : k) * (a⁻¹) ^ 2) := fun a ha => key a ha 1
    have k4 : ∀ a : k, a ≠ 0 → ((X + C a : k⟦X⟧) ^ 4)⁻¹ =
        mk (fun n => (-a⁻¹) ^ n * ((3 + n).choose 3 : k) * (a⁻¹) ^ 4) := fun a ha => key a ha 3
    have h0 : coeff 1 (((X + C (P 0 - P 1) : k⟦X⟧) ^ 2)⁻¹ *
        (((X + C (P 0 - P 2)) ^ 2)⁻¹ * ((X + C (P 0 - P 3)) ^ 4)⁻¹)) = 0 := by
      have := h 0
      unfold res at this
      rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton] at this
      exact this
    have h1 : coeff 1 (((X + C (P 1 - P 0) : k⟦X⟧) ^ 2)⁻¹ *
        (((X + C (P 1 - P 2)) ^ 2)⁻¹ * ((X + C (P 1 - P 3)) ^ 4)⁻¹)) = 0 := by
      have := h 1
      unfold res at this
      rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton] at this
      exact this
    have h2 : coeff 1 (((X + C (P 2 - P 0) : k⟦X⟧) ^ 2)⁻¹ *
        (((X + C (P 2 - P 1)) ^ 2)⁻¹ * ((X + C (P 2 - P 3)) ^ 4)⁻¹)) = 0 := by
      have := h 2
      unfold res at this
      rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton] at this
      exact this
    have h3 : coeff 3 (((X + C (P 3 - P 0) : k⟦X⟧) ^ 2)⁻¹ *
        (((X + C (P 3 - P 1)) ^ 2)⁻¹ * ((X + C (P 3 - P 2)) ^ 2)⁻¹)) = 0 := by
      have := h 3
      unfold res at this
      rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton] at this
      exact this
    rw [k2 _ (hne 0 1 (by decide)), k2 _ (hne 0 2 (by decide)), k4 _ (hne 0 3 (by decide)),
      r1] at h0
    rw [k2 _ (hne 1 0 (by decide)), k2 _ (hne 1 2 (by decide)), k4 _ (hne 1 3 (by decide)),
      r1] at h1
    rw [k2 _ (hne 2 0 (by decide)), k2 _ (hne 2 1 (by decide)), k4 _ (hne 2 3 (by decide)),
      r1] at h2
    rw [k2 _ (hne 3 0 (by decide)), k2 _ (hne 3 1 (by decide)), k2 _ (hne 3 2 (by decide)),
      r3] at h3
    have e0 := cancel _ _ _ _ (hni 0 1 (by decide)) (hni 0 2 (by decide)) (hni 0 3 (by decide)) 4 h0
    have e1 := cancel _ _ _ _ (hni 1 0 (by decide)) (hni 1 2 (by decide)) (hni 1 3 (by decide)) 4 h1
    have e2 := cancel _ _ _ _ (hni 2 0 (by decide)) (hni 2 1 (by decide)) (hni 2 3 (by decide)) 4 h2
    have e3 := cancel _ _ _ _ (hni 3 0 (by decide)) (hni 3 1 (by decide)) (hni 3 2 (by decide)) 2 h3
    have f : ∀ i j, (P i - P j)⁻¹ = -(P j - P i)⁻¹ := fun i j => by rw [← neg_sub, inv_neg]
    rw [f 0 3] at e0
    rw [f 1 0, f 1 3] at e1
    rw [f 2 0, f 2 1, f 2 3] at e2
    have c2 : (2 : k) ≠ 0 := by
      have : ((2 : ℕ) : k) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff k 5]; decide
      exact_mod_cast this
    have c4 : (4 : k) ≠ 0 := by
      have : ((4 : ℕ) : k) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff k 5]; decide
      exact_mod_cast this
    have hx := hni 3 0 (by decide)
    have hy := hni 3 1 (by decide)
    have hz := hni 3 2 (by decide)
    generalize (P 3 - P 0)⁻¹ = x at *
    generalize (P 3 - P 1)⁻¹ = y at *
    generalize (P 3 - P 2)⁻¹ = z at *
    have hs4 : 4 * (x + y + z) = 0 := by linear_combination -e0 - e1 - e2
    have hs : x + y + z = 0 := (mul_eq_zero.mp hs4).resolve_left c4
    have hf : 2 * (x * y * z) = 0 := by
      linear_combination e3 - (4 * (x + y + z) ^ 2 - 6 * (x * y + y * z + z * x)) * hs
    rcases mul_eq_zero.mp hf with h | h
    · exact c2 h
    · exact mul_ne_zero (mul_ne_zero hx hy) hz h
