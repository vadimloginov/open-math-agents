import OMAStatements.S_mo_342473
import Mathlib
-- ID: mo-342473
-- UTC: 2026-12-23T12:42:42Z
-- SHA: deef6956a4c05ff80ad343d199d54e8d89e1160f
-- Model: GPT-6

open Finset Filter OMA.S_mo_342473
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_342473.main := by
  intro N
  let f := Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p)
  have ht : Tendsto (fun n => ∑ i ∈ range n, f i) atTop atTop := by
    by_contra h
    exact not_summable_one_div_on_primes
      ((summable_iff_not_tendsto_nat_atTop_of_nonneg (f := f)
        (fun i => Set.indicator_nonneg (fun _ _ => by positivity) _)).mpr h)
  obtain ⟨X,hX⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (10000000 + 2 * (N : ℝ))))
  refine ⟨X+1, ?_⟩
  intro x hx k hk
  by_contra! hkn
  have xpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  let P := (range (x+1)).filter Nat.Prime
  let S := ∑ p ∈ P, (1 : ℝ) / p
  have hS : 10000000 + 2 * (N : ℝ) ≤ S := by
    simpa +unfoldPartialApp [S,P,sum_filter,f,Set.indicator] using! hX (x+1) (by omega)
  have s0 : 10000000 ≤ S := by linarith [(Nat.cast_nonneg (α := ℝ) N)]
  have pp (p) (hp : p ∈ P) := (mem_filter.mp hp).2
  let B := Icc 1 x
  have cb : B.card = x := by simp [B]
  let D (p y : ℕ) : ℝ := if p ∣ y then 1 else 0
  have dc (p : ℕ) : ∑ y ∈ B, D p y = ((x / p : ℕ) : ℝ) := by
    have eq : B.filter (p ∣ ·) = (range x.succ).filter (fun y => y ≠ 0 ∧ p ∣ y) := by
      ext y
      simp only [B,mem_filter,mem_Icc,mem_range]
      omega
    simp only [D, ← sum_filter, eq, sum_const, Nat.card_multiples', nsmul_eq_mul, mul_one]
  let w (y : ℕ) := ∑ p ∈ P, D p y
  have wc (y) (hy : y ∈ B) : w y = (y.primeFactors.card : ℝ) := by
    obtain ⟨a,b⟩ := mem_Icc.mp hy
    have eq : P.filter (· ∣ y) = y.primeFactors := by
      ext p
      simp only [P,mem_filter,mem_range,Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.1.2,h.2,by omega⟩,fun h => ⟨⟨by have := Nat.le_of_dvd a h.2.1; omega,h.1⟩,h.2.1⟩⟩
    simp only [w,D,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]
  have low : (x : ℝ)*S - x ≤ ∑ y ∈ B, w y := by
    have cp' : P.card ≤ x := by
      rw [← cb]
      apply card_le_card
      intro p hp
      exact mem_Icc.mpr ⟨(pp p hp).pos, Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩
    unfold w S
    rw [sum_comm,mul_sum]
    refine le_trans (sub_le_sub_left (show (P.card : ℝ) ≤ x by exact_mod_cast cp') _) ?_
    rw [← show ∑ _p ∈ P, (1:ℝ) = P.card by simp, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    rw [dc,mul_one_div,sub_le_iff_le_add,div_le_iff₀ (by exact_mod_cast (pp p hp).pos : (0:ℝ) < p),add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := x) (pp p hp).pos).le
  have pair (p) (hp : p ∈ P) (q) (hq : q ∈ P) :
      ∑ y ∈ B, D p y * D q y ≤ (x : ℝ)*(1/p)*(1/q) + (if p = q then (x : ℝ)*(1/p) else 0) := by
    by_cases h : p = q
    · subst q
      simp only [if_true]
      have e : ∀ y, D p y * D p y = D p y := by intro y; simp [D]
      simp_rw [e, dc]
      simp only [mul_one_div]
      refine le_trans (Nat.cast_div_le (m := x) (n := p) (α := ℝ)) ?_
      apply le_add_of_nonneg_left; positivity
    have co := (Nat.coprime_primes (pp p hp) (pp q hq)).mpr h
    have e : ∀ y, D p y * D q y = D (p*q) y := by
      intro y
      have iff : p*q ∣ y ↔ q ∣ y ∧ p ∣ y :=
        ⟨fun h => ⟨dvd_of_mul_left_dvd h,dvd_of_mul_right_dvd h⟩,fun h => co.mul_dvd_of_dvd_of_dvd h.2 h.1⟩
      simp [D,iff,ite_and]
    simp_rw [e,dc,if_neg h,add_zero,mul_one_div,div_div]
    rw [← Nat.cast_mul]
    exact Nat.cast_div_le
  have high : ∑ y ∈ B, (w y)^2 ≤ (x : ℝ)*S*S + x*S := by
    simp only [w,sq,sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((x : ℝ)*(1/p)*(1/q) + (if p = q then (x : ℝ)*(1/p) else 0)) := by
        apply sum_le_sum
        intro p hp
        rw [sum_comm]
        exact sum_le_sum (pair p hp)
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq, ← mul_sum, ← sum_mul]
        congr 1
        unfold S
        rw [mul_sum]
        exact sum_congr rfl fun p hp => if_pos hp
  have variance : ∑ y ∈ B, (w y - S)^2 ≤ 3*(x:ℝ)*S := by
    simp_rw [sub_sq, mul_comm 2 (w _), mul_assoc, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul,cb]
    linarith only [high, mul_le_mul_of_nonneg_right low (show 0 ≤ S by linarith)]
  let R := Icc 2 x
  let bad (y : ℕ) := ∑ d ∈ R, D (d*d) y
  have series (n : ℕ) (hn : 2 ≤ n) :
      ∑ d ∈ Icc 2 n, (1:ℝ)/((d:ℝ)*d) ≤ 3/4 - 1/(n:ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n+1), Nat.cast_succ]
      have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have e : 1/(((n:ℝ)+1)*(n+1)) ≤ 1/(n:ℝ) - 1/(n+1) := by
        field_simp
        linarith
      linarith
  have hb : ∑ y ∈ B, bad y ≤ (x:ℝ)*(3/4) := by
    unfold bad
    rw [sum_comm]
    calc
      _ ≤ ∑ d ∈ R, (x:ℝ)*(1/((d:ℝ)*d)) := by
        apply sum_le_sum
        intro d _
        rw [dc,mul_one_div,← Nat.cast_mul]
        exact Nat.cast_div_le
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ xpos.le
        by_cases h : 2 ≤ x
        · exact (series x h).trans (sub_le_self _ (by positivity))
        · norm_num [R,Icc_eq_empty_of_lt (by omega : x < 2)]
  let F (j y : ℕ) : ℝ := if numDivisors y = j then 1 else 0
  have count (j) : ∑ y ∈ B, F j y = (tally x j : ℝ) := by
    simp [F,tally,B]
  have small : S^2 * (tally x k : ℝ) ≤ 12*(x:ℝ)*S := by
    rw [← count, mul_sum]
    refine le_trans ?_ (show 4*(∑ y ∈ B, (w y - S)^2) ≤ 12*(x:ℝ)*S by linarith)
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    unfold F
    split_ifs with h
    · have hle : w y ≤ (k:ℝ) := by
        rw [wc y hy,← h]
        norm_cast
        apply card_le_card
        intro p hp
        exact Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2
      have hw : w y ≤ S/2 := by linarith [show (k:ℝ) < N by exact_mod_cast hkn]
      linarith only [mul_nonneg (show 0 ≤ S-2*w y by linarith) (show 0 ≤ 3*S-2*w y by linarith)]
    · simp; positivity
  let L := ⌊199*S/200⌋₊
  let U := ⌊201*S/200⌋₊
  let J := Icc L U
  have jc : (J.card:ℝ) ≤ S/90 := by
    have lu : L ≤ U := Nat.floor_mono (by linarith : 199*S/200 ≤ 201*S/200)
    unfold J
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    unfold L U
    linarith [Nat.lt_floor_add_one (199*S/200),Nat.floor_le (by linarith : 0 ≤ 201*S/200)]
  let good (y : ℕ) := ∑ j ∈ J, F (2^j) y
  have gg : S^2 * (∑ y ∈ B, good y) ≤ (S/90)*(12*(x:ℝ)*S) := by
    unfold good
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ _j ∈ J, 12*(x:ℝ)*S := by
        apply sum_le_sum
        intro j _
        rw [count]
        exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_not_gt (hk.2 (2^j))) (sq_nonneg S)) small
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right jc (by
          have : 0 ≤ S := by linarith
          positivity)
  have dn (d y) : 0 ≤ D d y := by unfold D; split <;> norm_num
  have fn (j y) : 0 ≤ F j y := by unfold F; split <;> norm_num
  have cover (y) (hy : y ∈ B) :
      S^2 ≤ S^2*bad y + S^2*good y + 40000*(w y-S)^2 := by
    have bn : 0 ≤ bad y := sum_nonneg fun d _ => dn _ _
    have gn : 0 ≤ good y := sum_nonneg fun j _ => fn _ _
    have b0 := mul_nonneg (sq_nonneg S) bn
    have g0 := mul_nonneg (sq_nonneg S) gn
    by_cases sf : Squarefree y
    · by_cases near : 199*S/200 ≤ w y ∧ w y ≤ 201*S/200
      · rw [wc y hy] at near
        have jm : y.primeFactors.card ∈ J := mem_Icc.mpr
          ⟨by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ 199*S/200)).trans near.1,
           Nat.le_floor near.2⟩
        have val : numDivisors y = 2^y.primeFactors.card := by
          rw [numDivisors,Nat.card_divisors sf.ne_zero]
          calc
            _ = ∏ _p ∈ y.primeFactors, (2:ℕ) := by
              apply prod_congr rfl
              intro p hp
              obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hp
              rw [Nat.factorization_eq_one_of_squarefree sf a b]
            _ = _ := by simp
        have ge : 1 ≤ good y := by
          simpa only [good,F,val,if_true] using
            (single_le_sum (f := fun j => F (2^j) y) (fun _ _ => fn _ _) jm)
        linarith only [b0,mul_le_mul_of_nonneg_left ge (sq_nonneg S),sq_nonneg (w y-S)]
      · have aux : S^2 ≤ 40000*(w y-S)^2 := by
          by_cases h : 199*S/200 ≤ w y
          · have h' := lt_of_not_ge (fun e => near ⟨h,e⟩)
            linarith only [mul_nonneg (show 0 ≤ 200*w y-201*S by linarith) (show 0 ≤ 200*w y-199*S by linarith)]
          · linarith only [mul_nonneg (show 0 ≤ 201*S-200*w y by linarith) (show 0 ≤ 199*S-200*w y by linarith)]
        linarith
    · rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p,hp,hd⟩ := sf
      obtain ⟨a,b⟩ := mem_Icc.mp hy
      have pr : p ∈ R := mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd a (dvd_of_mul_right_dvd hd)).trans b⟩
      have be : 1 ≤ bad y := by
        simpa only [D,hd,if_true] using
          (single_le_sum (f := fun d => D (d*d) y) (fun _ _ => dn _ _) pr)
      linarith only [g0,mul_le_mul_of_nonneg_left be (sq_nonneg S),sq_nonneg (w y-S)]
  have total := sum_le_sum cover
  rw [sum_const,nsmul_eq_mul,cb,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at total
  have pos : 0 < (x:ℝ)*S := mul_pos xpos (by linarith)
  linarith only [total,gg,mul_le_mul_of_nonneg_left hb (sq_nonneg S),variance,
    mul_le_mul_of_nonneg_left s0 pos.le,pos]

