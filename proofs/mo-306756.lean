import OMAStatements.S_mo_306756
import Mathlib

-- Problem: mo-306756
-- Upstream: https://mathoverflow.net/questions/306756
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_306756 Finset

namespace OMA.Aux_mo_306756

lemma foldSum (m : ℕ) (h : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc d => acc + (m - h d)) 0 =
      ∑ i ∈ range n, (m - h i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; rfl

lemma capped (m : ℕ) (f : ℕ → ℕ) :
    deltaFromHilbert m (fun i => Nat.min m (f i)) =
      ∑ i ∈ range m, (m - f i) := by
  rw [deltaFromHilbert, foldSum]
  apply sum_congr rfl
  intro i _
  change m - min m (f i) = _
  omega

lemma total (m n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i ≤ m) :
    (∑ i ∈ range n, (m - f i)) + (∑ i ∈ range n, f i) = n * m := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range n, m := sum_congr rfl fun i hi => Nat.sub_add_cancel (hf i (mem_range.mp hi))
    _ = _ := by simp

lemma twice (i : ℕ) : 2 * spaceDim i = (i+1)*(i+2) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (i+1))

lemma spaceSum (k : ℕ) :
    6 * (∑ i ∈ range k, spaceDim i) = k*(k+1)*(k+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    nlinarith [twice k]

lemma closed (k r : ℕ) (hr : r ≤ k+1) :
    let m := k*(k+1)/2+r
    6 * deltaFromHilbert m (spaceGenHilbert m) = 6*k*m - k*(k+1)*(k+2) := by
  intro m
  have hm : 2*m = k*(k+1)+2*r := by
    unfold m
    rw [mul_add, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k)]
  have hk : k ≤ m := by nlinarith
  unfold spaceGenHilbert
  rw [capped, ← sum_subset (range_mono hk) (by
    intro i _ hi
    have h : k ≤ i := by simpa using hi
    exact Nat.sub_eq_zero_of_le (by nlinarith [twice i]))]
  have ht := total m k spaceDim (by
    intro i hi
    nlinarith [twice i, Nat.mul_le_mul hi (Nat.succ_le_succ hi)])
  rw [← spaceSum, mul_assoc, ← ht, mul_add, Nat.add_sub_cancel]

lemma gaps (k : ℕ) : gapCount3 k = 2*k := by
  unfold gapCount3
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ 3, List.range_succ, List.range_succ, List.range_succ]
    have h₀ : 3*k % 3 = 0 := by omega
    have h₁ : (3*k+1) % 3 = 1 := by omega
    have h₂ : (3*k+2) % 3 = 2 := by omega
    simp only [List.filter_append, List.length_append, ih]
    simp [h₀, h₁, h₂, Nat.mul_succ]

end OMA.Aux_mo_306756

open OMA.Aux_mo_306756

theorem OMA.solution : type_of% @OMA.S_mo_306756.main := by
  have genus (d : ℕ) (hd : 2 ≤ d) :
      4 * castelnuovoP3 d + d % 2 = (d - 2)^2 := by
    unfold castelnuovoP3
    let x := d / 2 - 1
    change 4 * (x * _) + _ = _
    by_cases h : d % 2 = 0
    · rw [h, show (d+1)/2-1 = x by unfold x; omega,
        show d-2 = 2*x by unfold x; omega]
      ring
    · rw [show d%2 = 1 by omega, show (d+1)/2-1 = x+1 by unfold x; omega,
        show d-2 = 2*x+1 by unfold x; omega]
      ring
  refine ⟨?_, ?_, ?_, closed, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, gaps⟩, ?_, ?_, ?_⟩
  · intro m h hm hh
    rw [deltaFromHilbert, foldSum, ← hh]
    exact single_le_sum (f := fun i => m - h i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hm)
  · intro m
    unfold planeHilbert
    rw [capped]
    have ht := total m m planeDim (by intro i hi; exact hi)
    have hs : 2 * (∑ i ∈ range m, planeDim i) = m*(m+1) := by
      clear ht
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, mul_add, ih, planeDim]; ring
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one]; nlinarith
  · intro m h hh
    unfold spaceGenHilbert
    rw [capped, deltaFromHilbert, foldSum]
    exact sum_le_sum fun i _ => Nat.sub_le_sub_left (hh i) m
  · intro m hm
    unfold spaceGenHilbert planeHilbert
    rw [capped, capped]
    apply sum_lt_sum
    · intro i _
      apply Nat.sub_le_sub_left
      unfold planeDim
      nlinarith [twice i]
    · refine ⟨1, mem_range.mpr (by omega), ?_⟩
      change m - 3 < m - 2
      omega
  · intro u
    refine ⟨u, ?_⟩
    funext i
    fin_cases i
    · change u 0 * 1 + u 1 * 0 + u 2 * 0 = u 0; ring
    · change u 0 * 0 + u 1 * 1 + u 2 * 0 = u 1; ring
    · change u 0 * 0 + u 1 * 0 + u 2 * 1 = u 2; ring
  · rintro ⟨L, h⟩
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    change L 0 * 1 + L 1 * 0 + L 2 * 0 = 0 at a
    change L 0 * 0 + L 1 * 1 + L 2 * 0 = 0 at b
    change L 0 * 1 + L 1 * 1 + L 2 * 0 = 1 at c
    simp at a b c
    omega
  · intro u
    refine ⟨u 0, u 2 - u 0 - u 1, u 1, ?_⟩
    funext i
    fin_cases i
    · change u 0 * 1 * 1 + (u 2 - u 0 - u 1) * 1 * 0 + u 1 * 0 * 0 = u 0; ring
    · change u 0 * 0 * 0 + (u 2 - u 0 - u 1) * 0 * 1 + u 1 * 1 * 1 = u 1; ring
    · change u 0 * 1 * 1 + (u 2 - u 0 - u 1) * 1 * 1 + u 1 * 1 * 1 = u 2; ring
  · intro k n
    constructor
    · rintro ⟨a,b,c,rfl⟩
      by_cases hb : b = 0
      · subst b
        by_cases hc : c = 0
        · subst c; simp
        · right; nlinarith [Nat.pos_of_ne_zero hc]
      · right; nlinarith [Nat.pos_of_ne_zero hb]
    · intro h
      by_cases hz : n % 3 = 0
      · exact ⟨n/3,0,0,by simp; omega⟩
      by_cases ho : n % 3 = 1
      · exact ⟨n/3-k,1,0,by simp; omega⟩
      · exact ⟨n/3-k,0,1,by simp; omega⟩
  · intro d hd
    have g := genus d hd
    split
    · omega
    · have h : d-1 = d-3+2 := by omega
      have j : d-2 = d-3+1 := by omega
      rw [h]
      rw [j, show d%2 = 1 by omega] at g
      nlinarith
  · intro d a b hab ha hb
    have g := genus d (by omega)
    rw [show d-2 = a-1+(b-1) by omega] at g
    nlinarith [Nat.mod_lt d (by decide : 0 < 2), sq_nonneg ((a-1 : ℕ) - (b-1 : ℕ) : ℤ)]
  · intro d hd
    have g := genus d (by omega)
    unfold planeMaxGenus
    rw [show d-1 = d-2+1 by omega]
    have h : 4 * castelnuovoP3 d + 4 ≤ 2*((d-2+1)*(d-2)) := by
      have hh : 2 ≤ d-2 := by omega
      nlinarith [Nat.mul_le_mul hh hh, Nat.zero_le (d%2)]
    omega
