import OMAStatements.S_mo_348741
-- ID: mo-348741
-- UTC: 2026-12-26T16:46:12Z
-- SHA: fc99de85dec6da9cbe553fffcf38b5d680d1a91c
-- Model: unknown
-- The weighted character sum still needs a cancellation estimate.
-- The unweighted estimate and the limiting ratio also remain open here.
open OMA.S_mo_348741 Finset

theorem OMA.partial_1 (N : ℕ) :
    sumCD N (fun c _ => c) - sumCD N (fun _ d => d) =
    sumAB N (fun a b => jacobiSym ((a : ℤ) - b) 3 * ((a : ℤ) - b)) := by
  let s := range (N + 1)
  let f (a b : ℕ) : ℤ := if 0 < a ∧ 0 < b ∧ ((a : ℤ) - b) % 3 = 1 ∧
    Good N (a^2 + a*b + b^2) then (a : ℤ) - b else 0
  have splitF (a b : ℕ) : f a b =
      (if b < a then f a b else 0) + (if a < b then f a b else 0) := by
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst b; simp [f]
    · simp [h, not_lt.mpr h.le]
  calc
    _ = ∑ a ∈ s, ∑ b ∈ s, f a b := by
      unfold sumCD
      simp only [← sum_sub_distrib]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      unfold f
      split <;> simp
    _ = _ := by
      rw [show (∑ a ∈ s, ∑ b ∈ s, f a b) = ∑ a ∈ s, ∑ b ∈ s, ((if b < a then f a b else 0) + (if a < b then f a b else 0)) from sum_congr rfl fun a _ => sum_congr rfl fun b _ => splitF a b]
      simp only [sum_add_distrib]
      rw [sum_comm (s := s) (t := s) (f := fun a b => if a < b then f a b else 0)]
      simp only [← sum_add_distrib]
      unfold sumAB
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      by_cases h : b < a
      · have ha : 0 < a := by omega
        have eq : b^2 + b*a + a^2 = a^2 + a*b + b^2 := by ring
        simp only [h, if_true, true_and]
        rw [jacobiSym.mod_left]
        have hr : ((a : ℤ) - b) % 3 = 0 ∨ ((a : ℤ) - b) % 3 = 1 ∨
            ((a : ℤ) - b) % 3 = 2 := by omega
        rcases hr with hr | hr | hr
        · have hb : ((b : ℤ) - a) % 3 ≠ 1 := by omega
          simp [f, ha, hr, hb, show jacobiSym 0 3 = 0 by norm_num]
        · have hb : ((b : ℤ) - a) % 3 ≠ 1 := by omega
          simp [f, ha, hr, hb]
        · have hb : ((b : ℤ) - a) % 3 = 1 := by omega
          simp [f, ha, hr, hb, eq, show jacobiSym 2 3 = -1 by norm_num]
      · simp [h]

