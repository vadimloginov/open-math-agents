import OMAStatements.S_mo_386588_two_colour
import Mathlib

-- Problem: mo-386588-two-colour
-- Upstream: https://mathoverflow.net/questions/386588-two-colour
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.T386588
open OMA.S_mo_386588_two_colour

theorem bne' {x y z : Bool} (h1 : x ≠ y) (h2 : y ≠ z) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem pair {n : Nat} {c : Nat → Bool} (h : Avoids n c) {a : Nat} (ha : 0 < a) (han : a < n)
    (h2 : 2 * a ≠ n) : c (n - a) ≠ c a := by
  intro he
  apply h (c a) [a, n - a]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨ha, han, rfl⟩
    · exact ⟨by omega, by omega, he⟩
  · simp only [List.sum_cons, List.sum_nil]; omega

theorem tri {n : Nat} {c : Nat → Bool} (h : Avoids n c) {a b d : Nat} (ha : 0 < a) (hab : a < b)
    (hbd : b < d) (hd : d < n) (hs : a + b + d = n) (e1 : c a = c b) (e2 : c b = c d) : False := by
  apply h (c a) [a, b, d]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨ha, by omega, rfl⟩
    · exact ⟨by omega, by omega, e1.symm⟩
    · exact ⟨by omega, hd, (e1.trans e2).symm⟩
  · simp only [List.sum_cons, List.sum_nil]; omega

theorem quad {n : Nat} {c : Nat → Bool} (h : Avoids n c) {a b d e : Nat} (ha : 0 < a) (hab : a < b)
    (hbd : b < d) (hde : d < e) (he : e < n) (hs : a + b + d + e = n) (e1 : c a = c b)
    (e2 : c b = c d) (e3 : c d = c e) : False := by
  apply h (c a) [a, b, d, e]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha, by omega, rfl⟩
    · exact ⟨by omega, by omega, e1.symm⟩
    · exact ⟨by omega, by omega, (e1.trans e2).symm⟩
    · exact ⟨by omega, he, ((e1.trans e2).trans e3).symm⟩
  · simp only [List.sum_cons, List.sum_nil]; omega

theorem part3 (n : Nat) (hn : 12 ≤ n) (c : Nat → Bool) (h : Avoids n c) : False := by
  have stepA : ∀ k, 2 ≤ k → 2 * k + 2 < n → c k = c 1 → c (k + 1) = c 1 := by
    intro k hk hkn hc
    by_contra hne
    have p := pair h (a := k + 1) (by omega) (by omega) (by omega)
    have e : c (n - (k + 1)) = c 1 := bne' p hne
    have e' : n - (k + 1) = n - 1 - k := by omega
    refine tri h (a := 1) (b := k) (d := n - 1 - k) (by omega) (by omega) (by omega) (by omega)
      (by omega) hc.symm ?_
    rw [hc, ← e', e]
  have stepB : ∀ k, 3 ≤ k → 2 * k + 4 < n → c k = c 2 → c (k + 2) = c 2 := by
    intro k hk hkn hc
    by_contra hne
    have p := pair h (a := k + 2) (by omega) (by omega) (by omega)
    have e : c (n - (k + 2)) = c 2 := bne' p hne
    have e' : n - (k + 2) = n - 2 - k := by omega
    refine tri h (a := 2) (b := k) (d := n - 2 - k) (by omega) (by omega) (by omega) (by omega)
      (by omega) hc.symm ?_
    rw [hc, ← e', e]
  obtain ⟨m, hm⟩ : ∃ m, m = (n - 1) / 2 := ⟨_, rfl⟩
  have hm2 : n = 2 * m + 1 ∨ n = 2 * m + 2 := by omega
  by_cases h21 : c 2 = c 1
  · have all : ∀ j, 2 + j ≤ m → c (2 + j) = c 1 := by
      intro j
      induction j with
      | zero => intro _; simpa using h21
      | succ j ih =>
        intro hj
        rw [show 2 + (j + 1) = 2 + j + 1 by omega]
        exact stepA (2 + j) (by omega) (by omega) (ih (by omega))
    have hA : ∀ k, 2 ≤ k → k ≤ m → c k = c 1 := fun k h1 h2 => by
      have := all (k - 2) (by omega)
      rwa [show 2 + (k - 2) = k by omega] at this
    exact tri h (a := n - 2 * m + 1) (b := m - 1) (d := m) (by omega) (by omega) (by omega)
      (by omega) (by omega) ((hA _ (by omega) (by omega)).trans (hA _ (by omega) (by omega)).symm)
      ((hA _ (by omega) (by omega)).trans (hA _ (by omega) (by omega)).symm)
  by_cases h31 : c 3 = c 1
  · have all : ∀ j, 3 + j ≤ m → c (3 + j) = c 1 := by
      intro j
      induction j with
      | zero => intro _; simpa using h31
      | succ j ih =>
        intro hj
        rw [show 3 + (j + 1) = 3 + j + 1 by omega]
        exact stepA (3 + j) (by omega) (by omega) (ih (by omega))
    have hA : ∀ k, 3 ≤ k → k ≤ m → c k = c 1 := fun k h1 h2 => by
      have := all (k - 3) (by omega)
      rwa [show 3 + (k - 3) = k by omega] at this
    rcases hm2 with hn' | hn'
    · exact tri h (a := 3) (b := m - 2) (d := m) (by omega) (by omega) (by omega)
        (by omega) (by omega) ((hA _ (by omega) (by omega)).trans (hA _ (by omega) (by omega)).symm)
        ((hA _ (by omega) (by omega)).trans (hA _ (by omega) (by omega)).symm)
    · exact tri h (a := 3) (b := m - 1) (d := m) (by omega) (by omega) (by omega)
        (by omega) (by omega) ((hA _ (by omega) (by omega)).trans (hA _ (by omega) (by omega)).symm)
        ((hA _ (by omega) (by omega)).trans (hA _ (by omega) (by omega)).symm)
  have h32 : c 3 = c 2 := bne' h31 (Ne.symm h21)
  have odd : ∀ j, 3 + 2 * j ≤ m → c (3 + 2 * j) = c 2 := by
    intro j
    induction j with
    | zero => intro _; simpa using h32
    | succ j ih =>
      intro hj
      rw [show 3 + 2 * (j + 1) = 3 + 2 * j + 2 by omega]
      exact stepB (3 + 2 * j) (by omega) (by omega) (ih (by omega))
  have hB : ∀ k, 2 ≤ k → k + 1 ≤ m → c k = c 2 := by
    intro k hk hkm
    by_contra hne
    have hk1 : c k = c 1 := bne' hne h21
    have hk2 : c (k + 1) = c 1 := stepA k hk (by omega) hk1
    obtain ⟨i, hi⟩ : ∃ i, k = 3 + 2 * i ∨ k + 1 = 3 + 2 * i := ⟨(k - 2) / 2, by omega⟩
    rcases hi with hi | hi
    · have := odd i (by omega)
      rw [← hi] at this
      exact hne this
    · have := odd i (by omega)
      rw [← hi, hk2] at this
      exact h21 this.symm
  by_cases h14 : 14 ≤ n
  · exact quad h (a := 2) (b := 3) (d := n - 4 - m) (e := m - 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) h32.symm (h32.trans (hB _ (by omega) (by omega)).symm)
      ((hB _ (by omega) (by omega)).trans (hB _ (by omega) (by omega)).symm)
  have h4 := hB 4 (by omega) (by omega)
  by_cases h12 : n = 12
  · subst h12
    have hm5 : m = 5 := by omega
    subst hm5
    by_cases h5 : c 5 = c 2
    · exact tri h (a := 3) (b := 4) (d := 5) (by omega) (by omega) (by omega) (by omega)
        (by omega) (h32.trans h4.symm) (h4.trans h5.symm)
    · have p := pair h (a := 5) (by omega) (by omega) (by omega)
      have h7 : c 7 = c 2 := bne' p h5
      exact tri h (a := 2) (b := 3) (d := 7) (by omega) (by omega) (by omega) (by omega)
        (by omega) h32.symm (h32.trans h7.symm)
  · have h13 : n = 13 := by omega
    subst h13
    have hm6 : m = 6 := by omega
    subst hm6
    have h5 := hB 5 (by omega) (by omega)
    by_cases h6 : c 6 = c 2
    · exact tri h (a := 2) (b := 5) (d := 6) (by omega) (by omega) (by omega) (by omega)
        (by omega) h5.symm (h5.trans h6.symm)
    · have p := pair h (a := 6) (by omega) (by omega) (by omega)
      have h7 : c 7 = c 2 := bne' p h6
      exact tri h (a := 2) (b := 4) (d := 7) (by omega) (by omega) (by omega) (by omega)
        (by omega) h4.symm (h4.trans h7.symm)

theorem part1 : Avoids 11 (fun x => decide (x = 2 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 10)) := by
  intro b xs hnd hall hsum
  have key : ∀ b : Bool, ∀ S ∈ ((Finset.range 11).filter (fun x => 0 < x ∧
      decide (x = 2 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 10) = b)).powerset, S.sum id ≠ 11 := by
    decide +kernel
  apply key b xs.toFinset
  · rw [Finset.mem_powerset]
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨h1, h2, h3⟩ := hall x hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨h2, h1, h3⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hsum

theorem part2 : ¬ Avoids 11 (fun _ => false) := by
  intro h
  apply h false [1, 10] (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · decide

end OMA.T386588

theorem OMA.solution : type_of% @OMA.S_mo_386588_two_colour.main :=
  ⟨⟨_, OMA.T386588.part1⟩, OMA.T386588.part2, fun n hn c h => OMA.T386588.part3 n hn c h⟩
