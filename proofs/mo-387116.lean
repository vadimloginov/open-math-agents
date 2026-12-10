import OMAStatements.S_mo_387116
import Mathlib

-- Problem: mo-387116
-- Upstream: https://mathoverflow.net/questions/387116
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_387116
open OMA.S_mo_387116

theorem rigid {M H : Type} (ev0 ev1 : H → M) (hr : ∀ h : H, ev0 h = ev1 h) (f g : M) :
    A1Homotopy ev0 ev1 f g ↔ f = g := by
  constructor
  · intro h
    induction h with
    | refl f => rfl
    | step h => exact hr h
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl
    exact A1Homotopy.refl f

theorem finSum_single {A : Type} (Rg : RingData A) (hz1 : ∀ x, Rg.add Rg.zero x = x)
    (hz2 : ∀ x, Rg.add x Rg.zero = x) (n : Nat) (f : Nat → A) (j : Nat)
    (hf : ∀ k, k < n → k ≠ j → f k = Rg.zero) :
    finSum Rg n f = if j < n then f j else Rg.zero := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk hkj => hf k (by omega) hkj)]
    by_cases hjn : j < n
    · rw [if_pos hjn, if_pos (by omega), hf n (by omega) (by omega), hz2]
    · rw [if_neg hjn, hz1]
      by_cases hj : j = n
      · subst hj; rw [if_pos (by omega)]
      · rw [if_neg (by omega), hf n (by omega) (fun h => hj h.symm)]

theorem top_index {A : Type} (Rg : RingData A) (d : Nat) (p : Nat → A) (hp : HasDegLe Rg d p)
    (j : Nat) (hj : p j ≠ Rg.zero) :
    ∃ a, j ≤ a ∧ p a ≠ Rg.zero ∧ ∀ m, a < m → p m = Rg.zero := by
  classical
  have hex : ∃ i, ∀ m, i < m → p m = Rg.zero := ⟨d, hp⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h
    exact hj (Nat.find_spec hex j (by omega))
  · intro ha
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · have : j = 0 := by
        by_contra hj0
        exact hj (Nat.find_spec hex j (by omega))
      subst this
      rw [h0] at ha
      exact hj ha
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      apply this
      intro m hm
      by_cases hm' : m = Nat.find hex
      · rw [hm']; exact ha
      · exact Nat.find_spec hex m (by omega)

theorem finSum_int (n : Nat) (f : Nat → Int) :
    finSum intRing n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

end OMA.Aux_mo_387116

theorem OMA.solution : type_of% @OMA.S_mo_387116.main := by
  open OMA.S_mo_387116 OMA.Aux_mo_387116 Polynomial in
  refine ⟨⟨fun ev0 ev1 hr f g => rigid ev0 ev1 hr f g, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro M H n ev0 ev1 hr f g
    exact rigid _ _ (fun (hs : Fin n → H) => funext fun i => hr (hs i)) f g
  · intro f g
    exact ⟨fun t => (1 - t) * f + t * g, by ring, by ring⟩
  · intro A RA hRA dp dq p q hp hq hpq
    obtain ⟨hz1, hz2, hm0l, hm0r, hone, hdom⟩ := hRA
    have hc0 := congrFun hpq 0
    simp only [polyMul, polyMono, finSum, Nat.zero_sub, if_true, hz1] at hc0
    have hq0 : q 0 ≠ RA.zero := by
      intro h; rw [h, hm0r] at hc0; exact hone hc0.symm
    have hpk : ∀ k : Nat, 1 ≤ k → p k = RA.zero := by
      intro k hk
      by_contra hpk
      obtain ⟨a, hka, hpa, hpa'⟩ := top_index RA dp p hp k hpk
      obtain ⟨b, -, hqb, hqb'⟩ := top_index RA dq q hq 0 hq0
      have hc := congrFun hpq (a + b)
      simp only [polyMul, polyMono] at hc
      rw [finSum_single RA hz1 hz2 (a + b + 1) _ a] at hc
      · rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at hc
        rcases hdom _ _ hc with h | h
        · exact hpa h
        · exact hqb h
      · intro k hk hka'
        rcases Nat.lt_or_gt_of_ne hka' with h | h
        · rw [hqb' (a + b - k) (by omega), hm0r]
        · rw [hpa' k h, hm0l]
    refine ⟨hpk, ?_⟩
    simp only [eval1]
    rw [finSum_single RA hz1 hz2 (dp + 1) p 0 (fun k _ hk => hpk k (by omega)), if_pos (by omega)]
  · refine ⟨?_, ?_⟩
    · funext n
      have hz1 : ∀ x, dualIntRing.add dualIntRing.zero x = x := by
        intro x; simp [dualIntRing, dualAdd]
      have hz2 : ∀ x, dualIntRing.add x dualIntRing.zero = x := by
        intro x; simp [dualIntRing, dualAdd]
      simp only [polyMul]
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h | h
      · subst h; decide
      · subst h; decide
      · subst h; decide
      · rw [finSum_single dualIntRing hz1 hz2 (n + 1) _ (n + 7)]
        · rw [if_neg (by omega)]
          simp [polyMono, dualIntRing]; omega
        · intro k hk _
          rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h' | h' | h'
          · subst h'
            simp [nonRedUnit, nonRedUnitInv, dualIntRing, dualMul, show n ≠ 0 by omega,
              show n ≠ 1 by omega]
          · subst h'
            simp [nonRedUnit, nonRedUnitInv, dualIntRing, dualMul, show n - 1 ≠ 0 by omega,
              show n - 1 ≠ 1 by omega]
          · simp [nonRedUnit, nonRedUnitInv, dualIntRing, dualMul, show k ≠ 0 by omega,
              show k ≠ 1 by omega]
    · decide
  · intro m dp dq p q hp hq hpq
    set P : ℤ[X] := ∑ i ∈ Finset.range (dp + 1), C (p i) * X ^ i with hP
    set Q : ℤ[X] := ∑ i ∈ Finset.range (dq + 1), C (q i) * X ^ i with hQ
    have cP : ∀ j, P.coeff j = p j := by
      intro j
      rw [hP, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · simp only [Finset.mem_range] at h
        exact (hp j (by omega)).symm
    have cQ : ∀ j, Q.coeff j = q j := by
      intro j
      rw [hQ, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · simp only [Finset.mem_range] at h
        exact (hq j (by omega)).symm
    have hPQ : P * Q = X ^ m := by
      ext n
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_X_pow]
      have := congrFun hpq n
      simp only [polyMul, polyMono, finSum_int] at this
      simp only [cP, cQ]
      exact this
    have hdvd : P ∣ X ^ m := ⟨Q, hPQ.symm⟩
    obtain ⟨i, -, ⟨u, hu⟩⟩ := (dvd_prime_pow Polynomial.prime_X m).mp hdvd
    obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hr' := Int.isUnit_iff.mp hr
    have hPeq : P = C r * X ^ i := by
      have hrr : r * r = 1 := by rcases hr' with rfl | rfl <;> norm_num
      calc P = P * (C r * C r) := by rw [← C_mul, hrr, C_1, mul_one]
        _ = (P * C r) * C r := by ring
        _ = C r * X ^ i := by rw [hru, hu, mul_comm]
    refine ⟨i, r, hr', fun j => ?_⟩
    rw [← cP, hPeq, coeff_C_mul_X_pow]
