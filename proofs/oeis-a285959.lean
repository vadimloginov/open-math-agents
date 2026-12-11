import OMAStatements.S_oeis_a285959
import Mathlib

-- Problem: oeis-a285959
-- Upstream: https://oeis.org/A285959
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_oeis_a285959
open OMA.S_oeis_a285959

lemma tm_le (k : ℕ) : tm k ≤ 1 := by
  unfold tm
  omega

lemma tm_zero : tm 0 = 0 := by decide

lemma tm_even (k : ℕ) : tm (2*k) = tm k := by
  by_cases hk : k = 0
  · simp [hk]
  · unfold tm
    rw [show 2*k = 0+2*k by omega, Nat.digits_add 2 (by decide) 0 k (by decide) (Or.inr hk)]
    simp

lemma tm_odd (k : ℕ) : tm (2*k+1) = 1 - tm k := by
  unfold tm
  rw [show 2*k+1 = 1+2*k by omega, Nat.digits_add 2 (by decide) 1 k (by decide) (Or.inl (by decide))]
  simp only [List.sum_cons]
  omega

def q (k : ℕ) : Prop := tm k = 0 ∧ tm (k+1) = 1

instance : DecidablePred q := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def C (k : ℕ) := Nat.count q k

lemma C_succ (k : ℕ) : C (k+1) = C k + if q k then 1 else 0 := Nat.count_succ _ _

lemma C_le (k : ℕ) : C k ≤ k := Nat.count_le _

lemma C_even (k : ℕ) : C (2*k) + C k = k + tm k := by
  induction k with
  | zero => simp [C, tm_zero]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, C_succ, C_succ, C_succ]
    have h₀ := tm_le k
    have h₁ := tm_le (k+1)
    have h₂ : tm (2*k+1+1) = tm (k+1) := by
      rw [show 2*k+1+1 = 2*(k+1) by omega, tm_even]
    simp only [q, tm_even, tm_odd, h₂]
    rcases (show tm k = 0 ∨ tm k = 1 by omega) with hk | hk <;>
      rcases (show tm (k+1) = 0 ∨ tm (k+1) = 1 by omega) with hl | hl <;>
      simp [hk, hl] at * <;> omega

lemma C_odd (k : ℕ) : C (2*k+1) = C (2*k) + if tm k = 0 then 1 else 0 := by
  rw [C_succ]
  simp only [q, tm_even, tm_odd]
  have h := tm_le k
  split <;> split <;> omega

end OMA.Aux_oeis_a285959

namespace OMA.Aux_oeis_a285959
open OMA.S_oeis_a285959

def scan (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: w => if p = 0 ∧ c = 1 then scan c w else c :: scan c w

lemma scan_nonzero (p : ℕ) (hp : p ≠ 0) (w : List ℕ) : scan p w = scan 1 w := by
  cases w <;> simp [scan, hp]

lemma rep_scan (w : List ℕ) : rep01 w = scan 1 w := by
  induction w using rep01.induct with
  | case1 w ih => simp [rep01, scan, ih]
  | case2 c w h ih =>
    rw [rep01.eq_2 _ _ h, scan]
    simp only [one_ne_zero, false_and, if_false, List.cons.injEq, true_and]
    rw [ih]
    by_cases hc : c = 0
    · subst c
      cases w with
      | nil => rfl
      | cons d w =>
        have hd : d ≠ 1 := by
          intro hd
          subst d
          exact h _ rfl rfl
        simp [scan, hd]
    · exact (scan_nonzero c hc w).symm
  | case3 => rfl

lemma scan_append (p : ℕ) (l w : List ℕ) :
    scan p (l ++ w) = scan p l ++ scan (l.getLastD p) w := by
  induction l generalizing p with
  | nil => simp [scan]
  | cons c l ih =>
    simp only [List.cons_append, scan, ih]
    have h : (c::l).getLastD p = l.getLastD c := by exact List.getLastD_cons
    rw [h]
    split <;> simp

lemma tmWord_succ (m : ℕ) : tmWord (m+1) = tmWord m ++ [tm m] := by
  simp [tmWord, List.range_succ]

lemma tmWord_last (m : ℕ) (p : ℕ) : (tmWord (m+1)).getLastD p = tm m := by
  rw [tmWord_succ]
  simp

def W (k : ℕ) : List ℕ := rep01 (tmWord (2*k+2))

lemma W_zero : W 0 = [0] := by decide

lemma W_succ (k : ℕ) : W (k+1) = W k ++ if q k then [1,0] else [0] := by
  unfold W
  rw [show 2*(k+1)+2 = (2*k+2)+1+1 by omega, tmWord_succ, tmWord_succ]
  simp only [rep_scan, List.append_assoc, List.cons_append, List.nil_append]
  rw [scan_append, show 2*k+2 = (2*k+1)+1 by omega, tmWord_last]
  rw [show 2*k+2+1 = 2*(k+1)+1 by omega, show 2*k+2 = 2*(k+1) by omega]
  simp only [tm_even, tm_odd, q]
  have h₀ := tm_le k
  have h₁ := tm_le (k+1)
  rcases (show tm k = 0 ∨ tm k = 1 by omega) with hk | hk <;>
    rcases (show tm (k+1) = 0 ∨ tm (k+1) = 1 by omega) with hl | hl <;>
    simp [hk, hl, scan]

end OMA.Aux_oeis_a285959

namespace OMA.Aux_oeis_a285959
open OMA.S_oeis_a285959

lemma W_length (k : ℕ) : (W k).length = k + C k + 1 := by
  induction k with
  | zero => simp [W_zero, C]
  | succ k ih =>
    rw [W_succ, List.length_append, ih, C_succ]
    split <;> simp <;> omega

def f (k : ℕ) := k + C k + 2

lemma f_strict : StrictMono f := by
  intro x y h
  have hC : C x ≤ C y := Nat.count_monotone _ h.le
  unfold f
  omega

lemma block_getD (b : Prop) [Decidable b] (j : ℕ) :
    (if b then [1,0] else [0] : List ℕ).getD j 0 = 1 ↔ b ∧ j = 0 := by
  by_cases hb : b <;> cases j with
  | zero => simp [hb]
  | succ j => cases j <;> simp [hb, List.getD]

lemma W_getD (m j : ℕ) : (W m).getD j 0 = 1 ↔ ∃ k < m, q k ∧ j+1 = f k := by
  induction m with
  | zero =>
    rw [W_zero]
    cases j <;> simp [List.getD]
  | succ m ih =>
    rw [W_succ]
    by_cases hj : j < (W m).length
    · rw [List.getD_append _ _ _ _ hj, ih]
      have hlen := W_length m
      have hm : j+1 < f m := by unfold f; omega
      constructor
      · rintro ⟨k,hk,hq,he⟩
        exact ⟨k, by omega,hq,he⟩
      · rintro ⟨k,hk,hq,he⟩
        have hkm : k < m := by
          by_contra hn
          have := f_strict.monotone (show m ≤ k by omega)
          omega
        exact ⟨k,hkm,hq,he⟩
    · rw [List.getD_append_right _ _ _ _ (by omega), block_getD]
      have hlen := W_length m
      have hm : f m ≤ j+1 := by unfold f; omega
      constructor
      · rintro ⟨hq,he⟩
        exact ⟨m, by omega, hq, by unfold f; omega⟩
      · rintro ⟨k,hk,hq,he⟩
        have hkm : k = m := by
          by_contra hn
          have := f_strict (show k < m by omega)
          omega
        subst k
        exact ⟨hq, by unfold f at he; omega⟩

def P (i : ℕ) : Prop := 1 ≤ i ∧ A285957 i = 1

lemma P_iff (i : ℕ) : P i ↔ ∃ k, q k ∧ f k = i := by
  have hA : A285957 i = (W (i+1)).getD (i-1) 0 := by
    unfold A285957 W
    congr 3
  unfold P
  rw [hA, W_getD]
  constructor
  · rintro ⟨hi,k,hk,hq,he⟩
    exact ⟨k,hq,by omega⟩
  · rintro ⟨k,hq,he⟩
    have hf : k+2 ≤ f k := by unfold f; omega
    exact ⟨by omega,k,by omega,hq,by omega⟩

end OMA.Aux_oeis_a285959

namespace OMA.Aux_oeis_a285959
open OMA.S_oeis_a285959
open Filter

lemma q_infinite : (Set.ofPred q).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let m := n+1
  have h := tm_le m
  by_cases hm : tm m = 0
  · refine ⟨2*(2*m), ?_, by dsimp [m]; omega⟩
    change q (2*(2*m))
    simp [q, tm_even, tm_odd, hm]
  · refine ⟨2*(2*m+1), ?_, by dsimp [m]; omega⟩
    change q (2*(2*m+1))
    have hm' : tm m = 1 := by omega
    simp [q, tm_even, tm_odd, hm']

lemma P_infinite : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨k,hk,hn⟩ := q_infinite.exists_gt n
  refine ⟨f k, ?_, ?_⟩
  · exact (P_iff _).2 ⟨k,hk,rfl⟩
  · unfold f
    omega

lemma P_f (k : ℕ) : P (f k) ↔ q k := by
  rw [P_iff]
  constructor
  · rintro ⟨l,hl,he⟩
    rwa [f_strict.injective he] at hl
  · exact fun h => ⟨k,h,rfl⟩

noncomputable def K (n : ℕ) : ℕ := Nat.nth q (n-1)

lemma C_K (n : ℕ) : C (K n) = n-1 := Nat.count_nth_of_infinite q_infinite _

lemma a_eq (n : ℕ) : a n = f (K n) := by
  have h := Nat.nth_comp_of_strictMono (p := P) (n := n-1) f_strict
    (fun i hi => by
      obtain ⟨k,_,he⟩ := (P_iff i).1 hi
      exact ⟨k,he⟩)
    (fun hf => (P_infinite hf).elim)
  have hq : (fun i => P (f i)) = q := funext fun i => propext (P_f i)
  rw [hq] at h
  exact h.symm

def E (m : ℕ) : ℝ := |3 * (C m : ℝ) - (m : ℝ)|

lemma E_le (m : ℕ) : E m ≤ 2 * (m : ℝ) := by
  have h : (C m : ℝ) ≤ m := by exact_mod_cast C_le m
  have hn : (0:ℝ) ≤ C m := by positivity
  unfold E
  rw [abs_le]
  constructor <;> linarith

lemma E_even (m : ℕ) : E (2*m) ≤ E m + 3 := by
  have h : (C (2*m) : ℝ) + C m = m + tm m := by exact_mod_cast C_even m
  have ht : (tm m : ℝ) ≤ 1 := by exact_mod_cast tm_le m
  have ht₀ : (0:ℝ) ≤ tm m := by positivity
  unfold E
  push_cast
  rw [show 3 * (C (2*m) : ℝ) - 2 * m = -(3 * C m - m) + 3 * tm m by linarith]
  calc
    _ ≤ |-(3 * (C m : ℝ) - m)| + |3 * (tm m : ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 3 * (tm m : ℝ))]; linarith

lemma E_odd (m : ℕ) : E (2*m+1) ≤ E m + 5 := by
  have h := C_odd m
  have h' : (C (2*m+1) : ℝ) - C (2*m) = 0 ∨
      (C (2*m+1) : ℝ) - C (2*m) = 1 := by
    split at h
    · right
      have hh : (C (2*m+1) : ℝ) = C (2*m) + 1 := by exact_mod_cast h
      linarith
    · left
      have hh : (C (2*m+1) : ℝ) = C (2*m) := by exact_mod_cast (show C (2*m+1) = C (2*m) by omega)
      linarith
  have hb : |3 * ((C (2*m+1) : ℝ) - C (2*m)) - 1| ≤ 2 := by
    rcases h' with h' | h' <;> rw [h'] <;> norm_num
  have he := E_even m
  unfold E at *
  push_cast at *
  calc
    _ = |(3 * (C (2*m) : ℝ) - 2*m) + (3 * ((C (2*m+1) : ℝ) - C (2*m)) - 1)| := by
      congr 1; ring
    _ ≤ _ := by
      have hh := abs_add_le (3 * (C (2*m) : ℝ) - 2*m) (3 * ((C (2*m+1) : ℝ) - C (2*m)) - 1)
      linarith

lemma E_bound (δ : ℝ) (hδ : 0 < δ) : ∃ B : ℝ, ∀ m : ℕ, E m ≤ δ*m+B := by
  obtain ⟨M,hM⟩ := exists_nat_gt (5 / δ)
  have hM' : 5 < δ * (M : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hM
    linarith
  have hMpos : 0 < M := by
    by_contra hn
    have hzero : M = 0 := by omega
    simp [hzero] at hM'
    linarith
  refine ⟨4 * M, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 2*M
    · have hh : (m : ℝ) ≤ 2 * M := by exact_mod_cast hm.le
      have := E_le m
      have : 0 ≤ δ * (m : ℝ) := by positivity
      linarith
    · let k := m/2
      have hk : k < m := by dsimp [k]; omega
      have hkm : M+k ≤ m := by dsimp [k]; omega
      have hkm' : (M : ℝ) + k ≤ m := by exact_mod_cast hkm
      have hd := mul_le_mul_of_nonneg_left hkm' hδ.le
      have he : E m ≤ E k + 5 := by
        have hm' : m = 2*k ∨ m = 2*k+1 := by dsimp [k]; omega
        rcases hm' with hm' | hm'
        · rw [hm']
          linarith [E_even k]
        · rw [hm']
          exact E_odd k
      have hh := ih k hk
      linarith

end OMA.Aux_oeis_a285959

namespace OMA.Aux_oeis_a285959
open Filter OMA.S_oeis_a285959

lemma C_limit : Tendsto (fun m : ℕ => (C m : ℝ) / m) atTop (nhds (1/3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B,hB⟩ := E_bound ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (B/ε)
  refine ⟨M+1, ?_⟩
  intro m hm
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
  have hBm : B < ε * (m : ℝ) := by
    have h₁ := (div_lt_iff₀ hε).mp hM
    have h₂ := mul_le_mul_of_nonneg_right hMm hε.le
    linarith
  rw [Real.dist_eq, show (C m : ℝ) / m - 1/3 =
    (3 * C m - m) / (3*m) by field_simp, abs_div, abs_of_pos (by positivity : 0 < (3:ℝ)*m)]
  change E m / (3*m) < ε
  apply (div_lt_iff₀ (by positivity)).2
  have hp : 0 < ε * (m : ℝ) := by positivity
  linarith [hB m]

lemma K_tendsto : Tendsto K atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b+1, ?_⟩
  intro n hn
  have h := C_le (K n)
  rw [C_K] at h
  omega

lemma n_div_K_limit : Tendsto (fun n : ℕ => (n : ℝ) / K n) atTop (nhds (1/3)) := by
  have h₁ := C_limit.comp K_tendsto
  have h₂ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp K_tendsto
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [Function.comp_apply]
  have hc : C (K n) + 1 = n := by rw [C_K]; omega
  rw [← add_div, ← Nat.cast_add_one, hc]

lemma K_div_n_limit : Tendsto (fun n : ℕ => (K n : ℝ) / n) atTop (nhds 3) := by
  have h := n_div_K_limit.inv₀ (by norm_num)
  norm_num at h
  simpa only [inv_div] using h

end OMA.Aux_oeis_a285959

theorem OMA.solution : type_of% @OMA.S_oeis_a285959.main := by
  open OMA.Aux_oeis_a285959 OMA.S_oeis_a285959 Filter in
  have h := (K_div_n_limit.add (tendsto_const_nhds (x := (1:ℝ)))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : (3:ℝ) + 1 + 0 = 4 := by norm_num
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have ha : a n = K n + n + 1 := by rw [a_eq, f, C_K]; omega
  rw [ha]
  push_cast
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
