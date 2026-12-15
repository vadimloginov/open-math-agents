import OMAStatements.S_mo_138007
import Mathlib

-- Problem: mo-138007
-- Upstream: https://mathoverflow.net/questions/138007
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_138007
open OMA.S_mo_138007 PowerSeries

lemma localInv (d : ℕ) (hd : 1 ≤ d) :
    (1 - X ^ d) * eulerFactor d = 1 := by
  rw [sub_mul, one_mul]
  ext n
  rw [map_sub, coeff_X_pow_mul', coeff_one]
  simp only [eulerFactor, coeff_mk]
  by_cases hn : n = 0
  · subst n
    simp [show ¬ d ≤ 0 by omega]
  rw [if_neg hn]
  by_cases le : d ≤ n
  · simp only [if_pos le, Nat.dvd_sub_iff_left le (dvd_refl d), sub_self]
  · rw [if_neg le, if_neg (fun e => le (Nat.le_of_dvd (by omega) e)), sub_zero]

lemma localDer (d : ℕ) (hd : 1 ≤ d) :
    X * derivative ℤ (eulerFactor d) =
      eulerFactor d * (C (d : ℤ) * (eulerFactor d - 1)) := by
  have hi := localInv d hd
  have he := congrArg (derivative ℤ) hi
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, derivative_one,
    derivative_pow, derivative_X, mul_one, zero_sub] at he
  rw [map_natCast]
  have hx : (X : PowerSeries ℤ) ^ d = X ^ (d - 1) * X := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hx] at hi he
  linear_combination X * eulerFactor d * he -
    (X * derivative ℤ (eulerFactor d) + d * eulerFactor d) * hi

lemma prodDer (c : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ d ∈ s, 1 ≤ d) :
    X * derivative ℤ (∏ d ∈ s, eulerFactor d ^ c d) =
      (∏ d ∈ s, eulerFactor d ^ c d) *
      ∑ d ∈ s, C ((d : ℤ) * c d) * (eulerFactor d - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := localDer a (hs a (by simp))
    specialize ih fun d hd => hs d (Finset.mem_insert_of_mem hd)
    have hp : X * derivative ℤ (eulerFactor a ^ c a) =
        eulerFactor a ^ c a * (C ((a : ℤ) * c a) * (eulerFactor a - 1)) := by
      cases c a with
      | zero => simp
      | succ k =>
        rw [derivative_pow, Nat.add_sub_cancel, pow_succ, map_mul, map_natCast, map_natCast]
        rw [map_natCast] at h
        linear_combination ((↑(k + 1 : ℕ) : PowerSeries ℤ) * eulerFactor a ^ k) * h
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    linear_combination eulerFactor a ^ c a * ih +
      (∏ d ∈ s, eulerFactor d ^ c d) * hp

lemma points (c : ℕ → ℕ) (M k : ℕ) (hk : k ≤ M) :
    coeff k (∑ d ∈ Finset.Icc 1 M, C ((d : ℤ) * c d) * (eulerFactor d - 1)) =
      if k = 0 then 0 else (pointCount c k : ℤ) := by
  rw [map_sum]
  simp only [coeff_C_mul, map_sub, eulerFactor, coeff_mk, coeff_one]
  by_cases h : k = 0
  · simp [h]
  simp only [if_neg h]
  unfold pointCount
  push_cast
  symm
  trans ∑ d ∈ Finset.Icc 1 M, if d ∣ k then (d : ℤ) * c d else 0
  · apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hk)
    intro d hd hn
    exact if_neg fun he => hn (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hd).1, Nat.le_of_dvd (by omega) he⟩)
  apply Finset.sum_congr rfl
  intro d _
  split <;> simp_all

def extDim {h : ℕ} (L : ℕ → Fin h → ℕ) (n : ℕ) (c : Fin h) : ℕ :=
  if 2 ≤ n then L (n - 2) c else 0

def A {h : ℕ} (q : ℕ) (L : ℕ → Fin h → ℕ) (n : ℕ) : ℤ :=
  ∑ c : Fin h, ∑ j ∈ Finset.range (extDim L n c), (q : ℤ) ^ j

lemma weight {h : ℕ} (q : ℕ) (L : ℕ → Fin h → ℕ) (n : ℕ) :
    A q L n * (q - 1 : ℤ) + h = ∑ c : Fin h, (q : ℤ) ^ extDim L n c := by
  rw [A, Finset.sum_mul]
  simp [geom_sum_mul, Finset.sum_sub_distrib]

lemma shift {h : ℕ} (q : ℕ) (L : ℕ → Fin h → ℕ) (n : ℕ) :
    coeff n (zetaSeries q h L) = A q L (n + 2) := by
  simp [zetaSeries, effDivCount, A, extDim]

def B {h : ℕ} (q : ℕ) (L : ℕ → Fin h → ℕ) (n : ℕ) : ℤ :=
  A q L (n + 1) - q * A q L n

lemma numerator {h : ℕ} (q : ℕ) (L : ℕ → Fin h → ℕ) (n : ℕ) :
    coeff n ((1 - X) * (1 - C (q : ℤ) * X) * zetaSeries q h L) =
      B q L (n + 1) - B q L n := by
  have t (k : ℕ) : coeff k ((1 - C (q : ℤ) * X) * zetaSeries q h L) =
      B q L (k + 1) := by
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, shift]
    cases k with
    | zero => simp [coeff_zero_X_mul, B, A, extDim]
    | succ k => rw [coeff_succ_X_mul, shift]; rfl
  rw [mul_assoc, sub_mul, one_mul, map_sub, t]
  cases n with
  | zero => rw [coeff_zero_X_mul]; simp [B, A, extDim]
  | succ n => rw [coeff_succ_X_mul, t]

lemma symmetry (q g : ℕ) (a : ℕ → ℤ) (h : ℤ) (hq : 2 ≤ q)
    (rr : ∀ i j : ℕ, i + j = 2 * g + 2 →
      (q : ℤ)^i * (a j * (q - 1 : ℤ) + h) =
      (q : ℤ)^(g+1) * (a i * (q - 1 : ℤ) + h))
    (m r : ℕ) (mr : m + r = 2 * g) :
    (q : ℤ)^m * ((a (r+2) - q * a (r+1)) - (a (r+1) - q * a r)) =
    (q : ℤ)^g * ((a (m+2) - q * a (m+1)) - (a (m+1) - q * a m)) := by
  have e := rr m (r+2) (by omega)
  have f := rr (m+1) (r+1) (by omega)
  have l := rr (m+2) r (by omega)
  simp only [pow_succ] at e f l
  apply mul_left_cancel₀ (show (q : ℤ) * (q - 1) ≠ 0 from
    mul_ne_zero (by omega) (by omega))
  linear_combination (q : ℤ) * e - ((q : ℤ) + 1) * f + l

variable {g h : ℕ} {L : ℕ → Fin h → ℕ}

lemma highDim (large : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c, L n c = n + 1 - g)
    (n : ℕ) (hn : 2*g + 1 ≤ n) (c : Fin h) :
    extDim L n c + g + 1 = n := by
  unfold extDim
  split
  · rw [large _ (by omega)]
    omega
  · omega

lemma dualDim (large : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c, L n c = n + 1 - g)
    (dual : ∀ n : ℕ, n + 2 ≤ 2 * g →
      ∃ e : Fin h ≃ Fin h, ∀ c, L n c + g = L (2*g-2-n) (e c) + n + 1)
    (i j : ℕ) (ij : i+j = 2*g+2) :
    ∃ e : Fin h ≃ Fin h, ∀ c, extDim L i c + g + 1 = extDim L j (e c) + i := by
  by_cases hi : 2 ≤ i
  · by_cases hj : 2 ≤ j
    · obtain ⟨e, he⟩ := dual (i-2) (by omega)
      refine ⟨e, fun c => ?_⟩
      simp only [extDim, if_pos hi, if_pos hj]
      specialize he c
      rw [show 2*g-2-(i-2) = j-2 by omega] at he
      omega
    · refine ⟨Equiv.refl _, fun c => ?_⟩
      rw [highDim large i (by omega)]
      simp [extDim, hj]
  · refine ⟨Equiv.refl _, fun c => ?_⟩
    have t := highDim large j (by omega) c
    rw [show extDim L i c = 0 by simp [extDim, hi], Equiv.refl_apply]
    omega

lemma stable (q : ℕ) (hq : 2 ≤ q)
    (large : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c, L n c = n + 1 - g)
    (n : ℕ) (hn : 2*g + 1 ≤ n) : B q L n = h := by
  have t : A q L (n+1) * (q - 1 : ℤ) + h =
      q * (A q L n * (q - 1 : ℤ) + h) := by
    rw [weight, weight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    have e := highDim large n hn c
    have f := highDim large (n+1) (by omega) c
    rw [show extDim L (n+1) c = extDim L n c + 1 by omega, pow_succ, mul_comm]
  unfold B
  apply mul_right_cancel₀ (show (q - 1 : ℤ) ≠ 0 by omega)
  linear_combination t

end OMA.Aux_mo_138007

open OMA.Aux_mo_138007 OMA.S_mo_138007 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_138007.main := by
  constructor
  · intro q g h L hq _ init large dual
    let F := (1 - X) * (1 - C (q : ℤ) * X) * zetaSeries q h L
    let P := trunc (2*g+1) F
    have pc (n : ℕ) : P.coeff n = B q L (n+1) - B q L n := by
      unfold P F
      rw [coeff_trunc, numerator]
      split
      · rfl
      · rw [stable q hq large (n+1) (by omega), stable q hq large n (by omega), sub_self]
    have p0 : P.coeff 0 = 1 := by
      obtain ⟨c, hc, hz⟩ := init
      have one : A q L 2 = 1 := by
        unfold A
        rw [Finset.sum_eq_single c]
        · simp [extDim, hc]
        · intro b _ hb
          simp [extDim, hz b hb]
        · simp
      rw [pc]
      unfold B
      rw [one]
      simp [A, extDim]
    have sym (m : ℕ) (hm : m ≤ 2*g) :
        (q : ℤ)^m * P.coeff (2*g-m) = (q : ℤ)^g * P.coeff m := by
      rw [pc, pc]
      apply symmetry q g (A q L) h hq _ m (2*g-m) (by omega)
      intro i j ij
      obtain ⟨e, he⟩ := dualDim large dual i j ij
      rw [weight, weight, Finset.mul_sum, Finset.mul_sum]
      symm
      apply Fintype.sum_equiv e
      intro c
      rw [← pow_add, ← pow_add, show g+1+extDim L i c = i+extDim L j (e c) by
        specialize he c
        omega]
    have top : P.coeff (2*g) = (q : ℤ)^g := by
      simpa [p0] using sym 0 (Nat.zero_le _)
    have deg : P.natDegree = 2*g := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn
        rw [pc, stable q hq large (n+1) (by omega), stable q hq large n (by omega), sub_self]
      · rw [top]
        exact pow_ne_zero _ (by omega)
    refine ⟨P, ?_, deg, p0, top, ?_, sym⟩
    · ext n
      rw [Polynomial.coeff_coe, pc, numerator]
    · rw [Polynomial.eval_eq_sum_range, deg]
      simp only [one_pow, mul_one, pc, Finset.sum_range_sub, stable q hq large _ le_rfl]
      simp [B, A, extDim]
  · intro c M m hm
    unfold eulerProduct
    rw [prodDer c _ (fun d hd => (Finset.mem_Icc.mp hd).1), coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_mk, points c M p.2 (by omega)]
