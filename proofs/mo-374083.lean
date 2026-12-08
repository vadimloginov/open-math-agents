import OMAStatements.S_mo_374083
import Mathlib

-- Problem: mo-374083
-- Upstream: https://mathoverflow.net/questions/374083
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux374083
open OMA.S_mo_374083 Filter Topology

lemma T_succ (k : ℕ) : (k+1)*(k+1+1)/2 = k*(k+1)/2 + (k+1) := by
  have : (k+1)*(k+1+1) = k*(k+1) + (k+1)*2 := by ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

lemma T_succ2 (k : ℕ) : (k+2)*(k+2+1)/2 = (k+1)*(k+1+1)/2 + (k+2) := by
  have : (k+2)*(k+2+1) = (k+1)*(k+1+1) + (k+2)*2 := by ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

lemma T_pred (m : ℕ) : (m+1-1)*(m+1+2)/2 + 1 = (m+1)*(m+1+1)/2 := by
  have h1 : m + 1 - 1 = m := by omega
  have : (m+1)*(m+1+1) = m*(m+1+2) + 1*2 := by ring
  rw [h1, this, Nat.add_mul_div_right _ _ (by norm_num)]

lemma norm_rec (x : ℝ) (hx : 0 < x) (F : ℕ → ℝ)
    (hF : ∀ k, F (k+2) = x^(k+2) * F (k+1) + F k) (k : ℕ) :
    F (k+2) / x^((k+2)*(k+2+1)/2) =
      F (k+1) / x^((k+1)*(k+1+1)/2) + F k / x^(k*(k+1)/2) * (x⁻¹)^(2*k+3) := by
  rw [T_succ2, T_succ, hF k]
  have hx0 : x ≠ 0 := hx.ne'
  have e1 : x ^ (k*(k+1)/2 + (k+1) + (k+2)) = x ^ (k*(k+1)/2) * x^(k+1) * x^(k+2) := by
    rw [pow_add, pow_add]
  have e2 : x ^ (k*(k+1)/2 + (k+1)) = x ^ (k*(k+1)/2) * x^(k+1) := by
    rw [pow_add]
  rw [inv_pow, e1, e2]
  have ha : x ^ (k*(k+1)/2) ≠ 0 := pow_ne_zero _ hx0
  field_simp
  ring

lemma seq_facts (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (a : ℕ → ℝ) (h0 : 0 < a 0)
    (h01 : a 0 ≤ a 1) (h1 : a 1 ≤ a 0 * (1 + r))
    (hrec : ∀ k, a (k+2) = a (k+1) + a k * r^(2*k+3)) :
    Monotone a ∧ BddAbove (Set.range a) := by
  have pos : ∀ k, 0 < a k ∧ 0 < a (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, lt_of_lt_of_le h0 h01⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec]
      have := ih.1
      have := ih.2
      positivity
  have mono1 : ∀ k, a k ≤ a (k+1) := by
    intro k
    cases k with
    | zero => exact h01
    | succ n =>
      rw [hrec n]
      have := (pos n).1
      have := pow_pos hr0 (2*n+3)
      have := mul_pos (pos n).1 (pow_pos hr0 (2*n+3))
      linarith
  have step : ∀ k, a (k+1) ≤ a k * (1 + r^k) := by
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, zero_add]
      nlinarith
    | succ n =>
      rw [hrec n]
      have h1' := mono1 n
      have hle : r^(2*n+3) ≤ r^(n+1) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      have := mul_le_mul h1' hle (pow_pos hr0 _).le (pos n).2.le
      nlinarith
  have bound : ∀ k, a k ≤ a 0 * Real.exp (∑ j ∈ Finset.range k, r^j) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Real.exp_add]
      have e1 : 1 + r^n ≤ Real.exp (r^n) := by
        have := Real.add_one_le_exp (r^n); linarith
      have hp : 0 ≤ 1 + r^n := by positivity
      calc a (n+1) ≤ a n * (1 + r^n) := step n
        _ ≤ (a 0 * Real.exp (∑ j ∈ Finset.range n, r^j)) * Real.exp (r^n) :=
          mul_le_mul ih e1 hp (by have := h0; positivity)
        _ = _ := by ring
  refine ⟨monotone_nat_of_le_succ mono1, ⟨a 0 * Real.exp (1 / (1 - r)), ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  refine (bound k).trans ?_
  gcongr
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hr0.le hr1
  rw [← Finset.range_eq_Ico] at this
  simpa using this

theorem main_proof : ∀ x : ℝ, 1 < x →
    ∃ L R : ℝ, 1 ≤ L ∧ 1 < R ∧
      Filter.Tendsto (fun k : ℕ => P k x / Q k x) Filter.atTop (nhds R) ∧
      Filter.Tendsto (fun k : ℕ => Q k x / x ^ (k * (k + 1) / 2)) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => P k x / (R * x ^ (k * (k + 1) / 2))) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => (P k x - Q k x) / x ^ ((k - 1) * (k + 2) / 2))
        Filter.atTop (nhds (x * L * (R - 1))) := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := hx0.ne'
  have hr0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have hr1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, q = fun k => Q k x / x ^ (k * (k + 1) / 2) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun k => P k x / x ^ (k * (k + 1) / 2) := ⟨_, rfl⟩
  have hQrec : ∀ k, Q (k+2) x = x^(k+2) * Q (k+1) x + Q k x := fun k => rfl
  have hPrec : ∀ k, P (k+2) x = x^(k+2) * P (k+1) x + P k x := fun k => rfl
  have qrec : ∀ k, q (k+2) = q (k+1) + q k * x⁻¹^(2*k+3) := by
    intro k; subst hq; exact norm_rec x hx0 (fun k => Q k x) hQrec k
  have prec : ∀ k, p (k+2) = p (k+1) + p k * x⁻¹^(2*k+3) := by
    intro k; subst hp; exact norm_rec x hx0 (fun k => P k x) hPrec k
  have q0 : q 0 = 1 := by subst hq; simp [Q]
  have q1 : q 1 = 1 := by subst hq; simp [Q, hxne]
  have p0 : p 0 = 1 := by subst hp; simp [P]
  have p1 : p 1 = 1 + x⁻¹ := by subst hp; simp [P]; field_simp
  obtain ⟨qm, qb⟩ := seq_facts x⁻¹ hr0 hr1 q (by rw [q0]; norm_num) (by rw [q0, q1])
    (by rw [q0, q1]; linarith) qrec
  obtain ⟨pm, pb⟩ := seq_facts x⁻¹ hr0 hr1 p (by rw [p0]; norm_num) (by rw [p0, p1]; linarith)
    (by rw [p0, p1]; linarith) prec
  have hqL := tendsto_atTop_ciSup qm qb
  have hpM := tendsto_atTop_ciSup pm pb
  set L := ⨆ i, q i with hL
  set M := ⨆ i, p i with hM
  have L1 : 1 ≤ L := by rw [← q0]; exact le_ciSup qb 0
  have Lpos : 0 < L := by linarith
  -- the difference
  have Drec : ∀ k, P (k+2) x - Q (k+2) x = x^(k+2) * (P (k+1) x - Q (k+1) x) + (P k x - Q k x) := by
    intro k; rw [hPrec, hQrec]; ring
  have Dlow : ∀ k, 0 ≤ P k x - Q k x ∧ x^(k*(k+1)/2 + k) ≤ P (k+1) x - Q (k+1) x := by
    intro k
    induction k with
    | zero => simp [P, Q]
    | succ n ih =>
      refine ⟨le_trans (by positivity) ih.2, ?_⟩
      rw [Drec n, T_succ]
      have e : x ^ (n * (n + 1) / 2 + (n + 1) + (n + 1)) = x^(n+2) * x^(n*(n+1)/2 + n) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      have := mul_le_mul_of_nonneg_left ih.2 (pow_pos hx0 (n+2)).le
      linarith [ih.1]
  have gap : ∀ k, x⁻¹ ≤ p (k+1) - q (k+1) := by
    intro k
    have e : p (k+1) - q (k+1) = (P (k+1) x - Q (k+1) x) / (x^(k*(k+1)/2 + k) * x) := by
      subst hp hq
      try simp only
      rw [T_succ, ← pow_succ, sub_div]
      congr 2
    rw [e]
    have hpos : 0 < x^(k*(k+1)/2 + k) := pow_pos hx0 _
    calc x⁻¹ = x^(k*(k+1)/2 + k) / (x^(k*(k+1)/2 + k) * x) := by field_simp
      _ ≤ _ := by gcongr; exact (Dlow k).2
  have hdiff := hpM.sub hqL
  have ML : x⁻¹ ≤ M - L := by
    apply ge_of_tendsto hdiff
    rw [eventually_atTop]
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact gap m
  have MgtL : L < M := by linarith
  have Mpos : 0 < M := by linarith
  refine ⟨L, M / L, L1, by rw [lt_div_iff₀ Lpos]; linarith, ?_, ?_, ?_, ?_⟩
  · have := hpM.div hqL Lpos.ne'
    refine this.congr (fun k => ?_)
    subst hp hq
    try simp only
    have : x ^ (k * (k + 1) / 2) ≠ 0 := pow_ne_zero _ hxne
    rw [Pi.div_apply, div_div_div_cancel_right₀ this]
  · subst hq; exact hqL
  · have := hpM.div_const (M / L)
    have e : M / (M / L) = L := by field_simp
    rw [e] at this
    refine this.congr (fun k => ?_)
    subst hp
    try simp only
    rw [div_div, mul_comm]
  · have := (hdiff.const_mul x)
    have e : x * (M - L) = x * L * (M / L - 1) := by field_simp
    rw [e] at this
    refine this.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    subst hp hq
    try simp only
    rw [← T_pred m, pow_succ]
    have : x ^ ((m + 1 - 1) * (m + 1 + 2) / 2) ≠ 0 := pow_ne_zero _ hxne
    field_simp

end OMA.Aux374083

theorem OMA.solution : type_of% @OMA.S_mo_374083.main := OMA.Aux374083.main_proof
