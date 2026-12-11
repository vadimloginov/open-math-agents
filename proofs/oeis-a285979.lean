import OMAStatements.S_oeis_a285979
import Mathlib

-- Problem: oeis-a285979
-- Upstream: https://oeis.org/A285979
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_oeis_a285979

open OMA.S_oeis_a285979
open Filter

theorem tm_bit (n : ℕ) : tm n = 0 ∨ tm n = 1 := by
  unfold tm
  omega

theorem tm_even (n : ℕ) : tm (2*n) = tm n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold tm
    rw [show 2*(n+1) = 0 + 2*(n+1) by omega,
      Nat.digits_add 2 (by decide) 0 (n+1) (by decide) (Or.inr (by omega))]
    simp

theorem tm_odd (n : ℕ) : tm (2*n+1) = 1-tm n := by
  unfold tm
  rw [show 2*n+1 = 1+2*n by omega,
    Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  simp only [List.sum_cons]
  omega

theorem word_pair (n : ℕ) :
    tmWord (2*(n+1)) = tmWord (2*n) ++ [tm n, 1-tm n] := by
  unfold tmWord
  rw [show 2*(n+1) = (2*n+1)+1 by omega, List.range_succ, List.range_succ]
  simp [List.map_append, tm_even, tm_odd, List.append_assoc]

-- An occurrence crossing the boundary between pair k and pair k+1.
def cross (k : ℕ) : ℕ := if tm k = 1 ∧ tm (k+1) = 0 then 1 else 0

def skip (k : ℕ) : ℕ := if k = 0 then 0 else cross (k-1)

def emit (k : ℕ) : List ℕ :=
  if tm k = 0 then
    if skip k = 1 then [1] else [0,1]
  else
    if cross k = 1 then [1,1] else [1,0]

def pref : ℕ → List ℕ
  | 0 => []
  | n+1 => pref n ++ emit n

theorem skip_succ (n : ℕ) : skip (n+1) = cross n := by simp [skip]

theorem skip_bit (n : ℕ) : skip n = 0 ∨ skip n = 1 := by
  unfold skip cross
  split <;> (try split) <;> simp

theorem skip_tm (n : ℕ) (h : skip n = 1) : tm n = 0 := by
  cases n with
  | zero => simp [skip] at h
  | succ n =>
    rw [skip_succ] at h
    unfold cross at h
    split at h <;> simp_all

theorem cross_tm (n : ℕ) (h : cross n = 1) : tm n = 1 ∧ tm (n+1) = 0 := by
  unfold cross at h
  split at h <;> simp_all

-- The following invariant delays the unresolved boundary at the end of the prefix.
theorem transform_cons (n : ℕ) (w : List ℕ) :
    rep00 (tmWord (2*n) ++ tm n :: w) =
      pref n ++ rep00 (if skip n = 1 then w else tm n :: w) := by
  induction n generalizing w with
  | zero =>
    simp [tmWord, pref, skip]
  | succ n ih =>
    rw [word_pair, List.append_assoc]
    change rep00 (tmWord (2*n) ++ tm n :: (1-tm n) :: tm (n+1) :: w) = _
    rw [ih, pref, List.append_assoc, skip_succ]
    rcases tm_bit n with h | h <;> rcases tm_bit (n+1) with h' | h' <;>
      rcases skip_bit n with hs | hs
    all_goals
      first
      | have := skip_tm n hs; omega
      | simp [emit, cross, h, h', hs, rep00]

theorem length_emit (n : ℕ) : (emit n).length + skip n = 2 := by
  rcases tm_bit n with h | h <;> rcases skip_bit n with hs | hs
  all_goals
    first
    | have := skip_tm n hs; omega
    | simp [emit, h, hs] <;> split <;> simp

theorem zeros_emit (n : ℕ) : (emit n).count 0 + skip n + cross n = 1 := by
  rcases tm_bit n with h | h <;> rcases skip_bit n with hs | hs <;>
    rcases tm_bit (n+1) with h' | h'
  all_goals
    first
    | have := skip_tm n hs; omega
    | simp [emit, h, h', hs, cross]


def crosses : ℕ → ℕ
  | 0 => 0
  | n+1 => crosses n + cross n

def changes : ℕ → ℕ
  | 0 => 0
  | n+1 => changes n + if tm n ≠ tm (n+1) then 1 else 0

theorem cross_change (n : ℕ) :
    2*crosses n + tm n = changes n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [crosses, changes]
    rcases tm_bit n with h | h <;> rcases tm_bit (n+1) with h' | h'
    all_goals
      simp [cross, h, h'] at *
      omega

theorem change_odd (n : ℕ) : changes (2*n+1) = changes (2*n)+1 := by
  rw [changes, tm_even, tm_odd]
  rcases tm_bit n with h | h <;> simp [h]

theorem change_even (n : ℕ) : changes (2*n) + changes n = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, changes, change_odd, changes,
      show 2*n+1+1 = 2*(n+1) by omega, tm_even, tm_odd]
    rcases tm_bit n with h | h <;> rcases tm_bit (n+1) with h' | h'
    all_goals
      simp [h, h'] at *
      omega

theorem pref_length_count (n : ℕ) :
    (pref n).length + crosses n = 2*n + skip n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pref, List.length_append, crosses, skip_succ]
    have := length_emit n
    omega

theorem pref_zeros_count (n : ℕ) :
    (pref n).count 0 + 2*crosses n = n + skip n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pref, List.count_append, crosses, skip_succ]
    have := zeros_emit n
    omega

theorem pref_length_lo (n : ℕ) : n ≤ (pref n).length := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref, List.length_append]
    have := length_emit n
    rcases skip_bit n with h | h <;> omega

theorem pref_length_hi (n : ℕ) : (pref n).length ≤ 2*n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref, List.length_append]
    have := length_emit n
    omega

theorem pref_mono {n m : ℕ} (h : n ≤ m) : pref n <+: pref m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m h ih =>
    exact ih.trans (by rw [pref]; exact List.prefix_append _ _)

theorem transform_pref (n : ℕ) : pref n <+: rep00 (tmWord (2*(n+1))) := by
  rw [word_pair]
  rw [transform_cons]
  exact List.prefix_append _ _

theorem pref_get {l l' : List ℕ} (h : l <+: l') {i : ℕ} (hi : i < l.length) :
    l'.getD i 0 = l.getD i 0 := by
  obtain ⟨v, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

theorem letter_pref (n i : ℕ) (hi : 1 ≤ i) (hil : i ≤ (pref n).length) :
    A285978 i = (pref n).getD (i-1) 0 := by
  unfold A285978
  rw [show 2*i+4 = 2*((i+1)+1) by omega]
  have h : i-1 < (pref (i+1)).length := by
    have := pref_length_lo (i+1)
    omega
  rw [pref_get (transform_pref (i+1)) h]
  rcases le_total n (i+1) with hnm | hmn
  · exact pref_get (pref_mono hnm) (by omega)
  · exact (pref_get (pref_mono hmn) h).symm

def pos (i : ℕ) : Prop := 1 ≤ i ∧ A285978 i = 0

instance (i : ℕ) : Decidable (pos i) := by
  unfold pos
  infer_instance

theorem count_congr' (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (n : ℕ) (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun i hi => h i (by omega))]
    rw [if_congr (h n (by omega)) rfl rfl]

theorem count_get (l : List ℕ) :
    Nat.count (fun i => l.getD i 0 = 0) l.length = l.count 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Nat.count_succ']
    change Nat.count (fun i => l.getD i 0 = 0) l.length + (if x = 0 then 1 else 0) =
      (x::l).count 0
    rw [ih]
    by_cases hx : x = 0 <;> simp [hx]

theorem count_pref (n : ℕ) :
    Nat.count pos ((pref n).length+1) = (pref n).count 0 := by
  rw [Nat.count_succ']
  have h0 : ¬ pos 0 := by simp [pos]
  rw [if_neg h0, Nat.add_zero, ← count_get]
  apply count_congr'
  intro i hi
  have h := letter_pref n (i+1) (by omega) (by omega)
  simpa [pos] using h ▸ Iff.rfl (a := A285978 (i+1) = 0)


def err (n : ℕ) : ℝ := 3*(changes n : ℝ)-2*n

theorem err_even (n : ℕ) : err (2*n) = -err n := by
  have h := change_even n
  have h' : (changes (2*n) : ℝ) + changes n = 2*(n : ℝ) := by exact_mod_cast h
  unfold err
  push_cast
  linarith

theorem err_odd (n : ℕ) : err (2*n+1) = 1-err n := by
  have h := change_odd n
  unfold err
  rw [h]
  push_cast
  have h' := err_even n
  unfold err at h'
  push_cast at h'
  linarith

theorem err_sq (n : ℕ) : (err n)^2 ≤ 4*(n:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [err, changes]
    · let m := n/2
      have hm : m < n := by dsimp [m]; omega
      have hrec := ih m hm
      have h : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
      rcases h with h | h
      · rw [h, err_even]
        push_cast
        nlinarith
      · rw [h, err_odd]
        push_cast
        nlinarith [sq_nonneg (err m+1)]

theorem tm_real (n : ℕ) : (tm n : ℝ) ≤ 1 := by
  rcases tm_bit n with h | h <;> simp [h]

theorem skip_real (n : ℕ) : (skip n : ℝ) ≤ 1 := by
  rcases skip_bit n with h | h <;> simp [h]

theorem zeros_linear (m : ℕ) :
    3*((pref m).count 0 : ℝ) =
      m - err m + 3*(tm m : ℝ) + 3*(skip m : ℝ) := by
  have h : ((pref m).count 0 : ℝ) + 2*(crosses m : ℝ) = m+skip m := by
    exact_mod_cast pref_zeros_count m
  have hc : 2*(crosses m : ℝ) + tm m = changes m := by
    exact_mod_cast cross_change m
  unfold err
  linarith

theorem zeros_lower (m : ℕ) : m ≤ 4*(pref m).count 0 + 64 := by
  by_cases hm : m < 64
  · omega
  · have hm' : (64:ℝ) ≤ m := by exact_mod_cast (show 64 ≤ m by omega)
    have he := err_sq m
    have he' : err m ≤ (m:ℝ)/4 := by
      by_contra! h
      have ha : 0 ≤ (m:ℝ)/4 := by positivity
      have hp : (m:ℝ)/4 * ((m:ℝ)/4) < err m * err m :=
        mul_self_lt_mul_self ha h
      nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (show 0 ≤ (m:ℝ)-64 by linarith)]
    have hz := zeros_linear m
    have h : (m:ℝ) ≤ 4*((pref m).count 0 : ℝ) := by
      linarith [show 0 ≤ (tm m:ℝ) by positivity, show 0 ≤ (skip m:ℝ) by positivity]
    exact le_trans (by exact_mod_cast h) (Nat.le_add_right _ _)

theorem pos_infinite : (Set.ofPred pos).Infinite := by
  by_contra! hf
  let m := 4*(hf.toFinset.card+1)+64
  have h := zeros_lower m
  have h' := Nat.count_le_card hf ((pref m).length+1)
  rw [count_pref] at h'
  dsimp [m] at h h'
  omega

theorem pref_zeros_step (m : ℕ) : (pref (m+1)).count 0 ≤ (pref m).count 0 + 1 := by
  rw [pref, List.count_append]
  have := zeros_emit m
  omega

theorem pref_len_step (m : ℕ) : (pref (m+1)).length ≤ (pref m).length + 2 := by
  rw [pref, List.length_append]
  have := length_emit m
  omega

theorem nth_bracket (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, (pref m).count 0 = n ∧
      a n ≤ (pref m).length ∧ (pref m).length ≤ a n + 2 := by
  have hcount : Nat.count pos (a n + 1) = n := by
    change Nat.count pos (Nat.nth pos (n-1) + 1) = n
    rw [Nat.count_nth_succ_of_infinite pos_infinite]
    omega
  have hprev : Nat.count pos (a n) = n-1 := by
    exact Nat.count_nth_of_infinite pos_infinite _
  have ha : 1 ≤ a n := (Nat.nth_mem_of_infinite pos_infinite (n-1)).1
  have hex : ∃ m, a n ≤ (pref m).length := ⟨a n, pref_length_lo _⟩
  let m := Nat.find hex
  have hml : a n ≤ (pref m).length := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pref] at hml
    simp at hml
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  change m = k+1 at hk
  have hkl : (pref k).length < a n := by
    have hp := Nat.find_min hex (show k < m by omega)
    omega
  have h1 := Nat.count_monotone pos (show a n+1 ≤ (pref m).length+1 by omega)
  rw [hcount, count_pref] at h1
  have h2 := Nat.count_monotone pos (show (pref k).length+1 ≤ a n by omega)
  rw [count_pref, hprev] at h2
  have h3 := pref_zeros_step k
  have h4 := pref_len_step k
  rw [← hk] at h3 h4
  exact ⟨m, by omega, hml, by omega⟩

theorem pref_error (m : ℕ) :
    2*((pref m).length : ℝ) - 10*((pref m).count 0 : ℝ) =
      3*err m - 9*(tm m : ℝ) - 8*(skip m : ℝ) := by
  have h : ((pref m).length : ℝ) + crosses m = 2*(m:ℝ)+skip m := by
    exact_mod_cast pref_length_count m
  have hc : 2*(crosses m : ℝ) + tm m = changes m := by
    exact_mod_cast cross_change m
  have hz := zeros_linear m
  unfold err at *
  linarith

theorem nth_error_sq (n : ℕ) (hn : 1 ≤ n) :
    ((a n : ℝ)-5*n)^2 ≤ 3000*((n:ℝ)+1) := by
  obtain ⟨m, hz, hle, hle'⟩ := nth_bracket n hn
  have hm := zeros_lower m
  rw [hz] at hm
  have hm' : (m:ℝ) ≤ 4*(n:ℝ)+64 := by exact_mod_cast hm
  have he := pref_error m
  rw [hz] at he
  have hl : (a n:ℝ) ≤ ((pref m).length:ℝ) := by exact_mod_cast hle
  have hl' : ((pref m).length:ℝ) ≤ (a n:ℝ)+2 := by exact_mod_cast hle'
  have hab : |(a n:ℝ)-5*n| ≤ 2*|err m|+11 := by
    have ht := tm_real m
    have hs := skip_real m
    have ht0 : 0 ≤ (tm m:ℝ) := by positivity
    have hs0 : 0 ≤ (skip m:ℝ) := by positivity
    have hea := le_abs_self (err m)
    have heb := neg_abs_le (err m)
    have hec := abs_nonneg (err m)
    rw [abs_le]
    constructor <;> linarith
  have hsq : ((a n:ℝ)-5*n)^2 ≤ (2*|err m|+11)^2 := by
    have hn0 := abs_nonneg ((a n:ℝ)-5*n)
    rw [← sq_abs ((a n:ℝ)-5*n)]
    exact pow_le_pow_left₀ hn0 hab 2
  have he2 := err_sq m
  have he3 := sq_abs (err m)
  nlinarith [sq_nonneg (2*|err m|-11)]

end OMA.Aux_oeis_a285979

theorem OMA.solution : type_of% @OMA.S_oeis_a285979.main := by
  open OMA.S_oeis_a285979 OMA.Aux_oeis_a285979 Filter in
  apply Metric.tendsto_atTop.2
  intro e he
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (6000/e^2))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) < n := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN) hn'
  have h2 : 6000/e^2 < (n:ℝ) := lt_of_lt_of_le ((le_max_right _ _).trans_lt hN) hn'
  have h3 : 6000 < (n:ℝ)*e^2 := (div_lt_iff₀ (by positivity)).mp h2
  have hnp : (0:ℝ) < n := by linarith
  have hbound := nth_error_sq n (by exact_mod_cast h1.le)
  have hsmall : ((a n:ℝ)-5*n)^2 < (e*n)^2 := by
    have hh := mul_lt_mul_of_pos_left h3 hnp
    nlinarith
  rw [Real.dist_eq, show (a n:ℝ)/n-5 = ((a n:ℝ)-5*n)/n by field_simp]
  rw [abs_div, abs_of_nonneg hnp.le, div_lt_iff₀ hnp]
  by_contra! h
  have hh := mul_self_le_mul_self (show 0 ≤ e*(n:ℝ) by positivity) h
  rw [← sq, ← sq, sq_abs] at hh
  linarith
