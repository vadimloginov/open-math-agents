import OMAStatements.S_oeis_a285973
import Mathlib

-- Problem: oeis-a285973
-- Upstream: https://oeis.org/A285973
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_oeis_a285973
open OMA.S_oeis_a285973
open Filter

lemma tm_le (n : ℕ) : tm n ≤ 1 := by
  unfold tm
  omega

lemma tm_even (n : ℕ) : tm (2*n) = tm n := by
  rcases n with _ | n
  · rfl
  unfold tm
  rw [show 2*(n+1) = 0 + 2*(n+1) by omega,
    Nat.digits_add 2 (by decide) 0 (n+1) (by decide) (Or.inr (by omega))]
  simp

lemma tm_odd (n : ℕ) : tm (2*n+1) = 1 - tm n := by
  unfold tm
  rw [show 2*n+1=1+2*n by omega,
    Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  simp only [List.sum_cons]
  omega

lemma tm_zero : tm 0 = 0 := by decide

lemma word_succ (n : ℕ) : tmWord (n+1) = tmWord n ++ [tm n] := by
  simp [tmWord, List.range_succ]

lemma rep_append (w : List ℕ) (c : ℕ) :
    rep10 (w ++ [c]) =
      if w.getLast? = some 1 ∧ c = 0 then rep10 w else rep10 w ++ [c] := by
  induction w using rep10.induct generalizing c with
  | case1 w ih =>
    cases w with
    | nil => simp [rep10]
    | cons x xs =>
      simp only [List.cons_append, rep10]
      simp only [List.cons_append] at ih
      rw [ih]
      simp only [List.getLast?_cons_cons]
      split <;> simp_all
  | case2 b w h ih =>
    cases w with
    | nil =>
      by_cases hb : b = 1 <;> by_cases hc : c = 0
      · subst b; subst c; simp [rep10]
      · subst b; simp [rep10, hc]
      · subst c; simp [rep10, hb]
      · simp [rep10, hb, hc]
    | cons x xs =>
      have h' : ¬ (b = 1 ∧ x = 0) := by
        rintro ⟨hb,hx⟩
        subst b; subst x
        exact h _ rfl rfl
      rw [List.cons_append, rep10.eq_2, rep10.eq_2, ih]
      · simp only [List.getLast?_cons_cons]
        split <;> simp_all
      · intro t hb ht
        injection ht with hx _
        exact h' ⟨hb, hx⟩
      · intro t hb ht
        injection ht with hx _
        exact h' ⟨hb, hx⟩
  | case3 =>
    simp [rep10]


def C : ℕ → ℕ
  | 0 => 0
  | n+1 => C n + (if tm n = tm (n+1) then 0 else 1)

def D : ℕ → ℕ
  | 0 => 0
  | n+1 => D n + (if tm n = 1 ∧ tm (n+1) = 0 then 1 else 0)

def Q : ℕ → ℕ
  | 0 => 0
  | n+1 => Q n + (1 - tm n)

lemma C_le (n : ℕ) : C n ≤ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [C]
    split <;> omega

lemma C_even (n : ℕ) : C (2*n) = 2*n - C n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, C, C, ih, C]
    rw [tm_even, tm_odd, show 2*n+1+1=2*(n+1) by omega, tm_even]
    have h := tm_le n
    have h' := tm_le (n+1)
    have hc := C_le n
    split <;> split <;> split <;> omega

lemma C_odd (n : ℕ) : C (2*n+1) = 2*n+1 - C n := by
  rw [C, C_even, tm_even, tm_odd]
  have h := tm_le n
  have hc := C_le n
  split <;> omega

lemma D_C (n : ℕ) : 2*D n + tm n = C n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [D, C]
    have h := tm_le n
    have h' := tm_le (n+1)
    split <;> split <;> omega

lemma Q_even (n : ℕ) : Q (2*n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, Q, Q, ih, tm_even, tm_odd]
    have h := tm_le n
    omega

lemma Q_bounds (n : ℕ) : n ≤ 2*Q n + 1 ∧ 2*Q n ≤ n+1 := by
  obtain ⟨k,h⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2, by omega⟩
  rcases h with rfl | rfl
  · rw [Q_even]; omega
  · rw [Q, Q_even]; omega

def W (n : ℕ) := rep10 (tmWord n)
def L (n : ℕ) := (W n).length
def Z (n : ℕ) := (W n).count 0

lemma W_succ (n : ℕ) : W (n+2) =
    if tm n = 1 ∧ tm (n+1) = 0 then W (n+1) else W (n+1) ++ [tm (n+1)] := by
  unfold W
  rw [word_succ (n+1), rep_append, word_succ n]
  simp

lemma LZ (n : ℕ) : L (n+1) + D n = n+1 ∧ Z (n+1) + D n = Q (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [L, Z] at ih ⊢
    rw [W_succ, D, Q]
    have h := tm_le (n+1)
    by_cases hh : tm n = 1 ∧ tm (n+1) = 0
    · simp only [if_pos hh]
      omega
    · simp only [if_neg hh, List.length_append, List.length_singleton, List.count_append]
      by_cases ht : tm (n+1) = 0 <;> simp [ht] <;> omega

lemma L_bounds (n : ℕ) : L n ≤ n ∧ n ≤ 2*L n := by
  cases n with
  | zero => decide
  | succ n =>
    have h := LZ n
    have h' := D_C n
    have h'' := C_le n
    omega

lemma W_step (n : ℕ) : W n = W (n+1) ∨ W (n+1) = W n ++ [tm n] := by
  cases n with
  | zero => right; decide
  | succ n =>
    rw [W_succ]
    split <;> simp

lemma W_prefix (m n : ℕ) (h : m ≤ n) : W m <+: W n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n h ih =>
    apply ih.trans
    rcases W_step n with hh | hh
    · rw [hh]
    · rw [hh]; exact List.prefix_append _ _


lemma L_surj_aux (m n : ℕ) (h : n ≤ L m) : ∃ k, L k = n := by
  induction m with
  | zero =>
    have h0 : L 0 = 0 := by decide
    exact ⟨0, by omega⟩
  | succ m ih =>
    by_cases hm : n ≤ L m
    · exact ih hm
    · refine ⟨m+1, ?_⟩
      rcases W_step m with hw | hw
      · have hl : L m = L (m+1) := congrArg List.length hw
        omega
      · have hl : L (m+1) = L m + 1 := by simp [L, hw]
        omega

lemma L_surj (n : ℕ) : ∃ k, L k = n :=
  L_surj_aux (2*n) n (by have h := L_bounds (2*n); omega)

def P (i : ℕ) : Prop := 1 ≤ i ∧ A285972 i = 0
instance : DecidablePred P := fun i => inferInstanceAs (Decidable (1 ≤ i ∧ A285972 i = 0))

lemma A_last (m : ℕ) (hm : 0 < L m) :
    A285972 (L m) = (W m).getD (L m-1) 0 := by
  have hb := L_bounds m
  have hp := W_prefix m (2*L m+4) (by omega)
  obtain ⟨ys, hy⟩ := hp
  change (W (2*L m+4)).getD (L m-1) 0 = _
  rw [← hy, List.getD_append]
  change L m - 1 < L m
  omega

lemma count_L (m : ℕ) : Nat.count P (L m+1) = Z m := by
  induction m with
  | zero =>
    have h0 : L 0 = 0 := by decide
    have hz : Z 0 = 0 := by decide
    rw [h0, hz, Nat.count_one]
    simp [P]
  | succ m ih =>
    rcases W_step m with hw | hw
    · have hl : L m = L (m+1) := congrArg List.length hw
      have hz : Z m = Z (m+1) := congrArg (List.count 0) hw
      rw [← hl, ← hz, ih]
    · have hl : L (m+1) = L m + 1 := by simp [L, hw]
      have ha := A_last (m+1) (by omega)
      rw [hl, hw, Nat.add_sub_cancel, List.getD_append_right] at ha
      · change A285972 (L m+1) = _ at ha
        simp [L] at ha
        change A285972 (L m+1) = tm m at ha
        rw [hl, Nat.count_succ, ih]
        simp [P, ha, Z, hw, List.count_append]
        by_cases ht : tm m = 0 <;> simp [ht]
      · exact le_rfl


def E (n : ℕ) : ℝ := 3*(C n : ℝ) - 2*n

lemma E_even (n : ℕ) : E (2*n) = - E n := by
  unfold E
  rw [C_even, Nat.cast_sub (by have h := C_le n; omega)]
  push_cast
  ring

lemma E_odd (n : ℕ) : E (2*n+1) = 1 - E n := by
  unfold E
  rw [C_odd, Nat.cast_sub (by have h := C_le n; omega)]
  push_cast
  ring

lemma E_coarse (n : ℕ) : |E n| ≤ (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n
      simp [E, C]
    · let q := n/2
      have hq : q < n := by dsimp [q]; omega
      have hi := ih q hq
      have hcases : n = 2*q ∨ n = 2*q+1 := by dsimp [q]; omega
      rcases hcases with he | ho
      · rw [he, E_even, abs_neg]
        push_cast
        linarith [show (0:ℝ) ≤ q by positivity]
      · rw [ho, E_odd]
        have hb := abs_le.mp hi
        push_cast
        apply abs_le.mpr
        constructor <;> linarith [show (0:ℝ) ≤ q by positivity]

lemma E_fine (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    |E n| ≤ δ*n + (2*(1/δ)+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let q := n/2
    have hcases : n = 2*q ∨ n = 2*q+1 := by dsimp [q]; omega
    by_cases hqδ : (q : ℝ) < 1/δ
    · have hn : (n : ℝ) ≤ 2*(1/δ)+2 := by
        rcases hcases with he | ho
        · rw [he]; push_cast; linarith
        · rw [ho]; push_cast; linarith
      exact (E_coarse n).trans (by linarith [mul_nonneg hδ.le (show (0:ℝ) ≤ n by positivity)])
    · have hqδ' : 1 ≤ δ*(q : ℝ) := by
        have h := (div_le_iff₀ hδ).mp (le_of_not_gt hqδ)
        linarith
      have hq : q < n := by
        have hq0 : q ≠ 0 := by
          intro h
          simp [h] at hqδ'
          linarith
        dsimp [q] at *
        omega
      have hi := ih q hq
      rcases hcases with he | ho
      · rw [he, E_even, abs_neg]
        push_cast
        linarith
      · rw [ho, E_odd]
        push_cast
        have hb := abs_le.mp hi
        apply abs_le.mpr
        constructor <;> linarith [show (0:ℝ) ≤ 2*(1/δ) by positivity]

lemma LZ_error (n : ℕ) :
    |(L (n+1) : ℝ) - 4*(Z (n+1) : ℝ)| ≤ |E n|/2 + 5 := by
  have h := LZ n
  have h' := D_C n
  have hq := Q_bounds (n+1)
  have ht := tm_le n
  have hL : (L (n+1) : ℝ) + D n = n+1 := by exact_mod_cast h.1
  have hZ : (Z (n+1) : ℝ) + D n = Q (n+1) := by exact_mod_cast h.2
  have hD : 2*(D n : ℝ) + tm n = C n := by exact_mod_cast h'
  have hQ1 : (n:ℝ)+1 ≤ 2*(Q (n+1) : ℝ)+1 := by exact_mod_cast hq.1
  have hQ2 : 2*(Q (n+1) : ℝ) ≤ (n:ℝ)+1+1 := by exact_mod_cast hq.2
  have ht' : (tm n : ℝ) ≤ 1 := by exact_mod_cast ht
  have ht0 : (0:ℝ) ≤ tm n := by positivity
  have hE1 := le_abs_self (E n)
  have hE2 := neg_abs_le (E n)
  change 3*(C n : ℝ) - 2*n ≤ |E n| at hE1
  change -|E n| ≤ 3*(C n : ℝ) - 2*n at hE2
  apply abs_le.mpr
  constructor <;> linarith

lemma count_error (δ : ℝ) (hδ : 0 < δ) (p : ℕ) :
    |(p : ℝ) - 4*(Nat.count P (p+1) : ℝ)| ≤ δ*p + (1/δ+6) := by
  obtain ⟨m, hm⟩ := L_surj p
  rw [← hm, count_L]
  cases m with
  | zero =>
    have hl : L 0 = 0 := by decide
    have hz : Z 0 = 0 := by decide
    simp [hl, hz]
    positivity
  | succ n =>
    have h := LZ_error n
    have he := E_fine δ hδ n
    have hb : (n:ℝ)+1 ≤ 2*(L (n+1) : ℝ) := by exact_mod_cast (L_bounds (n+1)).2
    have hd := mul_le_mul_of_nonneg_left hb hδ.le
    linarith


lemma P_infinite : (Set.ofPred P).Infinite := by
  by_contra hf
  have hf' : (Set.ofPred P).Finite := Set.not_infinite.mp hf
  let k := hf'.toFinset.card
  have hc : Nat.count P (8*k+17+1) ≤ k := Nat.count_le_card hf' _
  have hc' : (Nat.count P (8*k+17+1) : ℝ) ≤ k := by exact_mod_cast hc
  have he := (abs_le.mp (count_error (1/2) (by norm_num) (8*k+17))).2
  push_cast at he
  norm_num at he
  linarith

lemma count_a (n : ℕ) (hn : 1 ≤ n) : Nat.count P (a n+1) = n := by
  change Nat.count P (Nat.nth P (n-1)+1) = n
  rw [Nat.count_nth_succ_of_infinite P_infinite]
  omega

end OMA.Aux_oeis_a285973

theorem OMA.solution : type_of% @OMA.S_oeis_a285973.main := by
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  rw [Metric.tendsto_atTop]
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  intro ε hε
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  obtain ⟨N, hN⟩ := exists_nat_gt (max 16 ((1/(ε/20)+6)/(ε/2)))
  refine ⟨N, ?_⟩
  intro n hn
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  have hcount := count_a n (by
    have h16 := (le_max_left (16:ℝ) ((1/(ε/20)+6)/(ε/2))).trans_lt hN
    have hh : (16:ℝ) ≤ n := h16.le.trans (by exact_mod_cast hn)
    exact_mod_cast (show (1:ℝ) ≤ n by linarith))
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  have hnR : (16:ℝ) ≤ n :=
    ((le_max_left (16:ℝ) ((1/(ε/20)+6)/(ε/2))).trans_lt hN).le.trans (by exact_mod_cast hn)
  have hn0 : (0:ℝ) < n := by linarith
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  have hc := (abs_le.mp (count_error (1/2) (by norm_num) (a n))).2
  rw [hcount] at hc
  norm_num at hc
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  have hup : (a n : ℝ) ≤ 9*n := by linarith
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  have he := count_error (ε/20) (by positivity) (a n)
  rw [hcount] at he
  have hB : 1/(ε/20)+6 < (ε/2)*n := by
    have hh : (1/(ε/20)+6)/(ε/2) < (n:ℝ) :=
      ((le_max_right (16:ℝ) _).trans_lt hN).trans_le (by exact_mod_cast hn)
    have := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hh
    linarith
  have hmul := mul_le_mul_of_nonneg_left hup (show 0 ≤ ε/20 by positivity)
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  have hh : |(a n : ℝ) - 4*n| < ε*n := by
    linarith [mul_pos hε hn0]
  rw [Real.dist_eq]
  open OMA.S_oeis_a285973 OMA.Aux_oeis_a285973 in
  rw [show (a n : ℝ)/n - 4 = ((a n : ℝ)-4*n)/n by field_simp, abs_div, abs_of_pos hn0]
  exact (div_lt_iff₀ hn0).2 hh
