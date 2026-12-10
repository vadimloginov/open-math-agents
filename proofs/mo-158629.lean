import OMAStatements.S_mo_158629
import Mathlib

-- Problem: mo-158629
-- Upstream: https://mathoverflow.net/questions/158629
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_158629
open OMA.S_mo_158629 PowerSeries
variable {R : Type} [CommRing R]

noncomputable def U (A : OnePlusSeries R) : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (A.2 ▸ isUnit_one)).unit

theorem U_val (A : OnePlusSeries R) : (U A : PowerSeries R) = A.1 :=
  IsUnit.unit_spec _

theorem U_inj : Function.Injective (U (R := R)) := by
  intro A B h
  apply Subtype.ext
  simpa only [U_val] using congrArg Units.val h

theorem U_one : U (oneSeries R) = 1 := by
  apply Units.ext
  simp [U_val, oneSeries]

theorem U_mul (A B : OnePlusSeries R) : U (mulSeries A B) = U A * U B := by
  apply Units.ext
  simp [U_val, mulSeries]

theorem c0 (A : OnePlusSeries R) : coeff 0 A.1 = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, A.2]

theorem c_mul_congr (A B C D : PowerSeries R) (n : ℕ)
    (hA : ∀ j ≤ n, coeff j A = coeff j C)
    (hB : ∀ j ≤ n, coeff j B = coeff j D) :
    coeff n (A * B) = coeff n (C * D) := by
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hA _ (by omega), hB _ (by omega)]

theorem c_mul_delta (A B C : OnePlusSeries R) (n : ℕ)
    (h : ∀ j < n, coeff j B.1 = coeff j C.1) :
    coeff n (mulSeries A B).1 - coeff n (mulSeries A C).1 =
      coeff n B.1 - coeff n C.1 := by
  change coeff n (A.1 * B.1) - coeff n (A.1 * C.1) = _
  rw [← map_sub, ← mul_sub, coeff_mul]
  rw [Finset.sum_eq_single (0,n)]
  · simp [c0, map_sub]
  · intro p hp hne
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hlt : p.2 < n := by
      by_contra hn
      apply hne
      exact Prod.ext (by omega) (by omega)
    simp [map_sub, h _ hlt]
  · simp

theorem c_step (A F : OnePlusSeries R) (k : ℕ)
    (h : ∀ j < k, coeff j F.1 = coeff j (oneSeries R).1) :
    coeff k (mulSeries A F).1 = coeff k A.1 +
      (coeff k F.1 - coeff k (oneSeries R).1) := by
  have hh := c_mul_delta A F (oneSeries R) k h
  change coeff k (A.1 * F.1) - coeff k (A.1 * 1) = _ at hh
  rw [mul_one] at hh
  exact eq_add_of_sub_eq' hh

theorem c_one_pos {n : ℕ} (hn : 0 < n) :
    coeff n (oneSeries R).1 = 0 := by
  simp [oneSeries, coeff_one, hn.ne']

noncomputable def factor (P : PowerStructure R) (k : ℕ) (b : R) :=
  P.pow (substPow k (oneSubX R)) (-b)

theorem factor_low (P : PowerStructure R) {k : ℕ} (hk : 0 < k) (b : R)
    (j : ℕ) (hj : j < k) :
    coeff j (factor P k b).1 = coeff j (oneSeries R).1 := by
  by_cases h0 : j = 0
  · subst j
    rw [c0, c0]
  have hnd : ¬ k ∣ j := by
    intro hd
    exact (not_le_of_gt hj) (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd)
  rw [factor, P.pow_substPow k hk]
  simp [substPow, substPowRaw, hnd, oneSeries, coeff_one, h0]

theorem factor_top (P : PowerStructure R) {k : ℕ} (hk : 0 < k) (b : R) :
    coeff k (factor P k b).1 = b := by
  rw [factor, P.pow_substPow k hk]
  simp [substPow, substPowRaw, Nat.div_self hk, P.oneSubX_neg_coeff1]

theorem factor_pow (P : PowerStructure R) (k : ℕ) (b m : R) :
    P.pow (factor P k b) m = factor P k (m * b) := by
  rw [factor, factor, ← P.pow_mul]
  congr 1
  ring

theorem step_low (A F : OnePlusSeries R) (k : ℕ)
    (h : ∀ j < k, coeff j F.1 = coeff j (oneSeries R).1)
    (j : ℕ) (hj : j < k) :
    coeff j (mulSeries A F).1 = coeff j A.1 := by
  change coeff j (A.1 * F.1) = _
  calc
    coeff j (A.1 * F.1) = coeff j (A.1 * 1) :=
      c_mul_congr _ _ _ _ _ (fun _ _ => rfl) (fun i hi => h i (by omega))
    _ = _ := by rw [mul_one]

theorem step_factor (P : PowerStructure R) (A : OnePlusSeries R)
    {k : ℕ} (hk : 0 < k) (b : R) :
    coeff k (mulSeries A (factor P k b)).1 = coeff k A.1 + b := by
  rw [c_step A _ k (factor_low P hk b), factor_top P hk, c_one_pos hk, sub_zero]

noncomputable def eulerSeq (P : PowerStructure R) (A : OnePlusSeries R) :
    ℕ → OnePlusSeries R :=
  Nat.rec (oneSeries R) (fun k acc =>
    mulSeries acc (factor P (k+1) (coeff (k+1) A.1 - coeff (k+1) acc.1)))

noncomputable def eulerB (P : PowerStructure R) (A : OnePlusSeries R) (k : ℕ) : R :=
  coeff k A.1 - coeff k (eulerSeq P A (k-1)).1

theorem prod_succ (n : ℕ) (f : ℕ → OnePlusSeries R) :
    prodSeries (n+1) f = mulSeries (prodSeries n f) (f (n+1)) := rfl

theorem seq_succ (P : PowerStructure R) (A : OnePlusSeries R) (n : ℕ) :
    eulerSeq P A (n+1) = mulSeries (eulerSeq P A n) (factor P (n+1) (eulerB P A (n+1))) := by
  simp only [eulerB, Nat.add_sub_cancel]
  rfl

theorem eulerSeq_prod (P : PowerStructure R) (A : OnePlusSeries R) (n : ℕ) :
    eulerSeq P A n = prodSeries n (fun k => factor P k (eulerB P A k)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seq_succ, prod_succ, ← ih]

theorem eulerSeq_coeff (P : PowerStructure R) (A : OnePlusSeries R) (n : ℕ) :
    ∀ j ≤ n, coeff j (eulerSeq P A n).1 = coeff j A.1 := by
  induction n with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [c0, c0]
  | succ n ih =>
    intro j hj
    change coeff j (mulSeries (eulerSeq P A n)
      (factor P (n+1) (coeff (n+1) A.1 - coeff (n+1) (eulerSeq P A n).1))).1 = _
    by_cases h : j = n+1
    · subst j
      rw [step_factor P _ (by omega)]
      ring
    · rw [step_low _ _ _ (factor_low P (by omega) _) _ (by omega)]
      exact ih _ (by omega)

theorem euler_unique (P : PowerStructure R) (A : OnePlusSeries R)
    (b b' : ℕ → R)
    (h : ∀ n j, j ≤ n →
      coeff j (prodSeries n (fun k => factor P k (b k))).1 = coeff j A.1)
    (h' : ∀ n j, j ≤ n →
      coeff j (prodSeries n (fun k => factor P k (b' k))).1 = coeff j A.1) :
    ∀ k, 1 ≤ k → b' k = b k := by
  have aux : ∀ n, prodSeries n (fun k => factor P k (b k)) =
      prodSeries n (fun k => factor P k (b' k)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hh := h (n+1) (n+1) le_rfl
      have hh' := h' (n+1) (n+1) le_rfl
      rw [prod_succ, step_factor P _ (Nat.succ_pos n), ih] at hh
      rw [prod_succ, step_factor P _ (Nat.succ_pos n)] at hh'
      have he : b (n+1) = b' (n+1) := add_left_cancel (hh.trans hh'.symm)
      rw [prod_succ, prod_succ, ih, he]
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    have hh := h (n+1) (n+1) le_rfl
    have hh' := h' (n+1) (n+1) le_rfl
    rw [prod_succ, step_factor P _ (Nat.succ_pos n), aux n] at hh
    rw [prod_succ, step_factor P _ (Nat.succ_pos n)] at hh'
    exact add_left_cancel (hh'.trans hh.symm)


theorem pow_oneSeries (P : PowerStructure R) (m : R) :
    P.pow (oneSeries R) m = oneSeries R := by
  have h : mulSeries (oneSeries R) (oneSeries R) = oneSeries R := by
    apply U_inj
    rw [U_mul, U_one, one_mul]
  have hh := P.mul_pow (oneSeries R) (oneSeries R) m
  rw [h] at hh
  have he := congrArg U hh
  rw [U_mul] at he
  apply U_inj
  rw [U_one]
  exact mul_left_cancel (show U (P.pow (oneSeries R) m) * U (P.pow (oneSeries R) m) =
    U (P.pow (oneSeries R) m) * 1 by rw [mul_one, ← he])

theorem pow_delta (P : PowerStructure R) (A B : OnePlusSeries R) (m : R)
    (k : ℕ) (hk : 0 < k) (h : ∀ j < k, coeff j A.1 = coeff j B.1) :
    coeff k (P.pow A m).1 - coeff k (P.pow B m).1 =
      m * (coeff k A.1 - coeff k B.1) := by
  let d := coeff k A.1 - coeff k B.1
  have he : ∀ j < k+1, coeff j A.1 = coeff j (mulSeries B (factor P k d)).1 := by
    intro j hj
    by_cases hh : j = k
    · subst j
      rw [step_factor P _ hk]
      dsimp [d]
      ring
    · rw [step_low _ _ k (factor_low P hk d) _ (by omega)]
      exact h j (by omega)
  have hp := P.pow_congr (k+1) _ _ m he k (by omega)
  rw [P.mul_pow, factor_pow, step_factor P _ hk] at hp
  rw [hp]
  dsimp [d]
  ring

theorem determine (P Q : PowerStructure R)
    (h : ∀ m : R, P.pow (oneSubX R) (-m) = Q.pow (oneSubX R) (-m))
    (A : OnePlusSeries R) (m : R) : P.pow A m = Q.pow A m := by
  have hf : ∀ k : ℕ, 0 < k → ∀ b, factor P k b = factor Q k b := by
    intro k hk b
    rw [factor, factor, P.pow_substPow k hk, Q.pow_substPow k hk, h]
  let b := eulerB P A
  have he : ∀ n, prodSeries n (fun k => factor P k (b k)) =
      prodSeries n (fun k => factor Q k (b k)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [prod_succ, prod_succ, ih, hf _ (Nat.succ_pos n)]
  have hp : ∀ n, P.pow (prodSeries n (fun k => factor P k (b k))) m =
      prodSeries n (fun k => factor P k (m * b k)) := by
    intro n
    induction n with
    | zero => exact pow_oneSeries P m
    | succ n ih => rw [prod_succ, prod_succ, P.mul_pow, ih, factor_pow]
  have hq : ∀ n, Q.pow (prodSeries n (fun k => factor P k (b k))) m =
      prodSeries n (fun k => factor P k (m * b k)) := by
    intro n
    induction n with
    | zero => exact pow_oneSeries Q m
    | succ n ih =>
      rw [prod_succ, prod_succ, Q.mul_pow, ih, hf _ (Nat.succ_pos n) (b (n+1)),
        factor_pow, ← hf _ (Nat.succ_pos n)]
  apply Subtype.ext
  apply PowerSeries.ext
  intro n
  have hc : ∀ j < n+1, coeff j A.1 = coeff j (prodSeries n (fun k => factor P k (b k))).1 := by
    intro j hj
    dsimp [b]
    rw [← eulerSeq_prod]
    exact (eulerSeq_coeff P A n j (by omega)).symm
  rw [P.pow_congr (n+1) _ _ m hc n (by omega),
    Q.pow_congr (n+1) _ _ m hc n (by omega), hp, hq]

theorem unit_bijective (P : PowerStructure R) (m : R) (hm : IsUnit m) :
    Function.Bijective (fun B : OnePlusSeries R => P.pow B m) := by
  obtain ⟨u, rfl⟩ := hm
  have h₁ : ∀ A, P.pow (P.pow A (u : R)) (↑u⁻¹ : R) = A := by
    intro A
    rw [← P.pow_mul, u.mul_inv, P.pow_one]
  have h₂ : ∀ A, P.pow (P.pow A (↑u⁻¹ : R)) (u : R) = A := by
    intro A
    rw [← P.pow_mul, u.inv_mul, P.pow_one]
  constructor
  · intro A B hab
    have he : P.pow A (u : R) = P.pow B (u : R) := hab
    rw [← h₁ A, ← h₁ B, he]
  · intro A
    exact ⟨P.pow A (↑u⁻¹ : R), h₂ A⟩

theorem regular_injective (P : PowerStructure R) (m : R)
    (hm : ∀ x : R, m * x = 0 → x = 0) :
    Function.Injective (fun B : OnePlusSeries R => P.pow B m) := by
  intro A B h
  apply Subtype.ext
  apply PowerSeries.ext
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      rw [c0, c0]
    · have hd := pow_delta P A B m k (Nat.pos_of_ne_zero hk) ih
      have hh : P.pow A m = P.pow B m := h
      rw [hh, sub_self] at hd
      exact sub_eq_zero.mp (hm _ hd.symm)

theorem first_coeff (P : PowerStructure R) (A : OnePlusSeries R) (m : R) :
    coeff 1 (P.pow A m).1 = m * coeff 1 A.1 := by
  have h := pow_delta P A (oneSeries R) m 1 (by omega) (by
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [c0, c0])
  rw [pow_oneSeries, c_one_pos (by omega : 0 < 1), sub_zero, sub_zero] at h
  exact h

theorem trunc_low (A : OnePlusSeries R) (k : ℕ) (j : ℕ) (hj : j < k) :
    coeff j (truncSeries k (fun n => coeff n A.1)).1 = coeff j A.1 := by
  by_cases h : j = 0
  · subst j
    rw [c0, c0]
  · simp [truncSeries, h, hj]

theorem trunc_top (b : ℕ → R) (k : ℕ) (hk : 0 < k) :
    coeff k (truncSeries k b).1 = 0 := by
  simp [truncSeries, hk.ne']

theorem pow_cancel (P : PowerStructure R) (A : OnePlusSeries R) (m : R) :
    mulSeries (P.pow A (-m)) (P.pow A m) = oneSeries R := by
  rw [← P.pow_add, neg_add_cancel, P.pow_zero]

theorem residual_delta (P : PowerStructure R) (A T : OnePlusSeries R) (m : R)
    (k : ℕ) (h : ∀ j < k, coeff j A.1 = coeff j (P.pow T m).1) :
    coeff k (mulSeries A (P.pow T (-m))).1 - coeff k (oneSeries R).1 =
      coeff k A.1 - coeff k (P.pow T m).1 := by
  have hh := c_mul_delta (P.pow T (-m)) A (P.pow T m) k h
  rw [pow_cancel P T m] at hh
  have hc : mulSeries (P.pow T (-m)) A = mulSeries A (P.pow T (-m)) := by
    apply U_inj
    rw [U_mul, U_mul, mul_comm]
  rw [hc] at hh
  exact hh

theorem exponent_criterion (P : PowerStructure R) (m : R) (A : OnePlusSeries R) :
    (∃ B : OnePlusSeries R, P.pow B m = A) ↔
      ∃ b : ℕ → R, b 0 = 1 ∧
        ∀ k ≥ 1, coeff k (mulSeries A (P.pow (truncSeries k b) (-m))).1 = m * b k := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨fun n => coeff n B.1, c0 B, ?_⟩
    intro k hk
    let T := truncSeries k (fun n => coeff n B.1)
    have hl : ∀ j < k, coeff j B.1 = coeff j T.1 :=
      fun j hj => (trunc_low B k j hj).symm
    have hd := pow_delta P B T m k hk hl
    rw [trunc_top _ _ hk, sub_zero] at hd
    have hr := residual_delta P (P.pow B m) T m k (P.pow_congr k B T m hl)
    rw [c_one_pos hk, sub_zero, hd] at hr
    exact hr
  · rintro ⟨b, hb, h⟩
    let B : OnePlusSeries R := ⟨PowerSeries.mk b, by rw [constantCoeff_mk, hb]⟩
    have hB : ∀ j, coeff j B.1 = b j := by
      intro j
      exact coeff_mk j b
    refine ⟨B, ?_⟩
    apply Subtype.ext
    apply PowerSeries.ext
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k = 0
      · subst k
        rw [c0, c0]
      · have hk' : 0 < k := Nat.pos_of_ne_zero hk
        let T := truncSeries k b
        have hl : ∀ j < k, coeff j B.1 = coeff j T.1 := by
          intro j hj
          by_cases he : j = 0
          · subst j
            rw [c0, c0]
          · rw [hB]
            simp [T, truncSeries, hj, he]
        have hp := P.pow_congr k B T m hl
        have hd := pow_delta P B T m k hk' hl
        rw [trunc_top _ _ hk', sub_zero, hB] at hd
        have hr := residual_delta P A T m k (fun j hj => (ih j hj).symm.trans (hp j hj))
        rw [c_one_pos hk', sub_zero] at hr
        have hh := h k hk'
        change coeff k (mulSeries A (P.pow T (-m))).1 = m * b k at hh
        rw [hh] at hr
        exact sub_left_inj.mp (hd.trans hr)


noncomputable def K (R : Type) [CommRing R] : Subgroup (PowerSeries R)ˣ :=
  (Units.map (constantCoeff (R := R)).toMonoidHom).ker

noncomputable def toK (A : OnePlusSeries R) : K R :=
  ⟨U A, MonoidHom.mem_ker.mpr (by
    apply Units.ext
    change constantCoeff (U A : PowerSeries R) = 1
    rw [U_val, A.2])⟩

noncomputable def fromK (u : K R) : OnePlusSeries R :=
  ⟨(u.1 : PowerSeries R), by
    have h := MonoidHom.mem_ker.mp u.2
    exact congrArg Units.val h⟩

theorem from_to (A : OnePlusSeries R) : fromK (toK A) = A :=
  Subtype.ext (U_val A)

theorem to_from (u : K R) : toK (fromK u) = u := by
  apply Subtype.ext
  apply Units.ext
  exact U_val (fromK u)

theorem from_inj : Function.Injective (fromK (R := R)) := by
  intro a b h
  rw [← to_from a, ← to_from b, h]

theorem to_one : toK (oneSeries R) = 1 := by
  apply Subtype.ext
  exact U_one

theorem to_mul (A B : OnePlusSeries R) :
    toK (mulSeries A B) = toK A * toK B := by
  apply Subtype.ext
  exact U_mul A B

theorem from_one : fromK (1 : K R) = oneSeries R := rfl

theorem from_mul (a b : K R) : fromK (a * b) = mulSeries (fromK a) (fromK b) := rfl

noncomputable def firstHom : K ℤ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (coeff 1 (fromK u).1)
  map_one' := by
    rw [from_one, c_one_pos (by omega : 0 < 1)]
    rfl
  map_mul' a b := by
    rw [from_mul]
    apply Multiplicative.toAdd.injective
    change coeff 1 ((fromK a).1 * (fromK b).1) = coeff 1 (fromK a).1 + coeff 1 (fromK b).1
    rw [coeff_one_mul, (fromK a).2, (fromK b).2, mul_one, mul_one]

noncomputable def expandHom (k : ℕ) (hk : k ≠ 0) : K R →* K R where
  toFun u := ⟨Units.map (PowerSeries.expand k hk).toMonoidHom u.1, by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change constantCoeff (PowerSeries.expand k hk (fromK u).1) = 1
    rw [constantCoeff_expand, (fromK u).2]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one _
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul _ _ _

theorem expand_from (k : ℕ) (hk : k ≠ 0) (u : K R) :
    fromK (expandHom k hk u) = substPow k (fromK u) := by
  apply Subtype.ext
  apply PowerSeries.ext
  intro n
  change coeff n (PowerSeries.expand k hk (fromK u).1) = coeff n (substPowRaw k (fromK u).1)
  rw [coeff_expand]
  simp [substPowRaw]

def Rel (N : ℕ) (a b : K R) : Prop :=
  ∀ j < N, coeff j (fromK a).1 = coeff j (fromK b).1

theorem rel_mul {N : ℕ} {a b c d : K R}
    (hab : Rel N a b) (hcd : Rel N c d) : Rel N (a * c) (b * d) := by
  intro j hj
  rw [from_mul, from_mul]
  exact c_mul_congr _ _ _ _ _ (fun i hi => hab i (by omega)) (fun i hi => hcd i (by omega))

theorem rel_cancel {N : ℕ} {a b c : K R}
    (h : Rel N (a*b) (a*c)) : Rel N b c := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he := c_mul_delta (fromK a) (fromK b) (fromK c) j (fun i hi => ih i hi (by omega))
    rw [← from_mul, ← from_mul, h j hj, sub_self] at he
    exact sub_eq_zero.mp he.symm

theorem rel_inv {N : ℕ} {a b : K R} (h : Rel N a b) :
    Rel N a⁻¹ b⁻¹ := by
  have hh : Rel N (b * a⁻¹) (a * a⁻¹) :=
    rel_mul (fun j hj => (h j hj).symm) (fun _ _ => rfl)
  rw [mul_inv_cancel, ← mul_inv_cancel b] at hh
  exact rel_cancel hh

theorem rel_pow {N : ℕ} {a b : K R} (h : Rel N a b) (n : ℕ) :
    Rel N (a ^ n) (b ^ n) := by
  induction n with
  | zero => intro j hj; simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact rel_mul ih h

theorem rel_zpow {N : ℕ} {a b : K R} (h : Rel N a b) (m : ℤ) :
    Rel N (a ^ m) (b ^ m) := by
  cases m with
  | ofNat n => exact rel_pow h n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    exact rel_inv (rel_pow h (n+1))

noncomputable def intStructure : PowerStructure ℤ where
  pow A m := fromK (toK A ^ m)
  pow_zero A := by rw [zpow_zero, from_one]
  pow_one A := by rw [zpow_one, from_to]
  mul_pow A B m := by rw [to_mul, mul_zpow, from_mul]
  pow_add A m n := by rw [zpow_add, from_mul]
  pow_mul A m n := by rw [to_from, zpow_mul]
  oneSubX_neg_coeff1 m := by
    have h := map_zpow firstHom (toK (oneSubX ℤ)) (-m)
    have hh := congrArg Multiplicative.toAdd h
    change coeff 1 (fromK (toK (oneSubX ℤ) ^ (-m))).1 =
      (-m) * coeff 1 (fromK (toK (oneSubX ℤ))).1 at hh
    rw [from_to] at hh
    rw [hh]
    simp [oneSubX, coeff_one, coeff_X]
  pow_substPow k hk A m := by
    have hn : k ≠ 0 := by omega
    have h : toK (substPow k A) = expandHom k hn (toK A) := by
      apply from_inj
      rw [from_to, expand_from, from_to]
    rw [h, ← map_zpow, expand_from]
  pow_congr N A B m h := by
    exact rel_zpow (a := toK A) (b := toK B) (fun j hj => by rw [from_to, from_to]; exact h j hj) m

theorem integer_case :
    (∃ P : PowerStructure ℤ,
      (∀ (m : ℤ), 2 ≤ |m| → ¬ ∃ B : OnePlusSeries ℤ, P.pow B m = oneAddX ℤ) ∧
      (∀ A : OnePlusSeries ℤ, ∃! B : OnePlusSeries ℤ, P.pow B 1 = A) ∧
      (∀ A : OnePlusSeries ℤ, ∃! B : OnePlusSeries ℤ, P.pow B (-1) = A)) := by
  refine ⟨intStructure, ?_, ?_, ?_⟩
  · intro m hm
    rintro ⟨B, hB⟩
    have hh := first_coeff intStructure B m
    rw [hB] at hh
    have h1 : coeff 1 (oneAddX ℤ).1 = 1 := by simp [oneAddX, coeff_one, coeff_X]
    rw [h1] at hh
    have hu : IsUnit m := isUnit_iff_dvd_one.mpr ⟨_, hh⟩
    rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at hm <;> norm_num at hm
  · intro A
    exact ⟨A, intStructure.pow_one A, fun B h => (intStructure.pow_one B).symm.trans h⟩
  · intro A
    have h := unit_bijective intStructure (-1) (by simp)
    obtain ⟨B, hB⟩ := h.2 A
    exact ⟨B, hB, fun C hC => h.1 (hC.trans hB.symm)⟩

end OMA.Aux_mo_158629

open OMA.S_mo_158629 OMA.Aux_mo_158629 in
theorem OMA.solution : type_of% @OMA.S_mo_158629.main := by
  refine ⟨?_, ?_, ?_, ?_, integer_case⟩
  · intro R _ P A
    let b := eulerB P A
    have h : ∀ N j, j ≤ N →
        PowerSeries.coeff j (prodSeries N (fun k => factor P k (b k))).1 = PowerSeries.coeff j A.1 := by
      intro N j hj
      rw [← eulerSeq_prod]
      exact eulerSeq_coeff P A N j hj
    exact ⟨b, h, fun b' h' => euler_unique P A b b' h h'⟩
  · intro R _ P Q h A m
    exact determine P Q h A m
  · intro R _ P m hm
    exact unit_bijective P m hm
  · intro R _ P m hm
    refine ⟨regular_injective P m hm, fun A => ⟨?_, exponent_criterion P m A⟩⟩
    rintro ⟨B, rfl⟩
    exact ⟨PowerSeries.coeff 1 B.1, first_coeff P B m⟩
