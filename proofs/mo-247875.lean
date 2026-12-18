import OMAStatements.S_mo_247875
import Mathlib

-- Problem: mo-247875
-- Upstream: https://mathoverflow.net/questions/247875
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_247875 in
theorem OMA.solution : type_of% @OMA.S_mo_247875.main := by
  have hs : ∀ n : ℕ, 0 < n → s n ≠ 0 := by
    intro n hn
    unfold s
    split_ifs with h
    · have : 1 ≤ n / 2 := by omega
      have : (1:ℚ) ≤ ((n/2 : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    · norm_num
  refine ⟨⟨⟨(0,1), by simp, rfl⟩, fun a ha => ⟨(0,1), by simp, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [times, ha]
  · intro i j
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩ <;>
    simp only [structureCoeff, s] <;>
    simp [show ∀ x : ℕ, (2*x+1+1)%2 = 0 by omega,
      show ∀ x : ℕ, (2*x+1)%2 = 1 by omega, show ∀ x : ℕ, (2*x)%2 = 0 by omega,
      show ∀ x y : ℕ, (2*x+1+(2*y+1+1))%2 = 1 by omega,
      show ∀ x y : ℕ, (2*x+1+1+(2*y+1))%2 = 1 by omega,
      show ∀ x y : ℕ, (2*x+1+(2*y+1))%2 = 0 by omega,
      show ∀ x y : ℕ, (2*x+1+1+(2*y+1+1))%2 = 0 by omega,
      show ∀ x : ℕ, (2*x+1+1)/2 = x+1 by omega,
      show ∀ x y : ℕ, (2*x+1+(2*y+1))/2 = x+y+1 by omega,
      show ∀ x y : ℕ, (2*x+1+1+(2*y+1+1))/2 = x+y+2 by omega] <;>
    push_cast <;> ring
  · intro n a b; simp [diff, times]; ring
  · intro n a; simp [diff]
  · intro n a
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [if_true]
      constructor
      · intro h; exact ⟨(a.2, 0), by simp [diff, s, Prod.ext_iff, h]⟩
      · rintro ⟨b, rfl⟩; simp [diff]
    · rw [if_neg (by omega)]
      have h1 := hs n hn
      have h2 := hs (n+1) (by omega)
      constructor
      · intro h
        have : a.1 = 0 := by
          simp [diff, Prod.ext_iff] at h; tauto
        exact ⟨(a.2 / s (n+1), 0), by simp [diff, Prod.ext_iff, this]; field_simp⟩
      · rintro ⟨b, rfl⟩; simp [diff]
  · intro p t
    constructor
    · intro h
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨h1, h2, ht⟩ := hc
      rcases Nat.lt_or_ge p 3 with hp | hp
      · have hp0 : p = 0 := by omega
        subst hp0
        have := h 0 0
        simp [structureCoeff] at this
        exact ht (by linarith)
      · rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
        · have := h 2 (2*k-2)
          unfold structureCoeff at this
          split_ifs at this <;> first | omega | simp_all
        · have := h 1 (2*k)
          unfold structureCoeff at this
          split_ifs at this <;> first | omega | simp_all
    · rintro (rfl | rfl | rfl) <;> intro i j <;> unfold structureCoeff <;>
        split_ifs <;> simp_all <;> omega
  · intro p t a; simp [evalAt, diff]
