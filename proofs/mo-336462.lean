import OMAStatements.S_mo_336462
import Mathlib

-- Problem: mo-336462
-- Upstream: https://mathoverflow.net/questions/336462
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_336462

theorem OMA.solution : type_of% @OMA.S_mo_336462.main := by
  classical
  intro A inst
  have charac (x y : ℤ → A) : DoubleTail x y ↔ {k : ℤ | x k ≠ y k}.Finite := by
    constructor
    · intro h
      obtain ⟨N, hN⟩ := h 1 zero_lt_one
      refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset ?_
      intro n hn
      change x n ≠ y n at hn
      have small : n.natAbs < N := by
        by_contra! hlarge
        specialize hN n hlarge
        have hd : ∃ k : ℕ, ∃ z : ℤ, z.natAbs = k ∧ shift n x z ≠ shift n y z :=
          ⟨0, 0, rfl, by simpa [shift] using hn⟩
        have hz : Nat.find hd = 0 :=
          Nat.eq_zero_of_le_zero (Nat.find_min' hd ⟨0, rfl, by simpa [shift] using hn⟩)
        rw [shiftDist, dif_pos hd, hz] at hN
        norm_num at hN
      exact ⟨by omega, by omega⟩
    · intro hf ε he
      obtain ⟨B, hb⟩ := (hf.image Int.natAbs).bddAbove
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one he (show (2 : ℝ)⁻¹ < 1 by norm_num)
      refine ⟨B + m, ?_⟩
      intro n hn
      unfold shiftDist
      split
      · rename_i hd
        obtain ⟨z, hz, hne⟩ := Nat.find_spec hd
        have hb' : (z + n).natAbs ≤ B := hb (Set.mem_image_of_mem Int.natAbs
          (show z + n ∈ {k : ℤ | x k ≠ y k} from hne))
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (show m ≤ Nat.find hd by omega)) hm
      · exact he
  refine ⟨charac, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp [charac]
  · intro x y h
    simpa only [charac, ne_comm] using h
  · intro x y z hxy hyz
    rw [charac] at *
    refine (hxy.union hyz).subset ?_
    intro k hk
    change x k ≠ y k ∨ y k ≠ z k
    exact or_iff_not_imp_left.mpr fun h e => hk ((not_not.mp h).trans e)
  · intro n x y
    rw [charac, charac]
    constructor
    · intro h
      exact h.preimage (f := fun k : ℤ => k + n) (fun _ _ _ _ he => add_right_cancel he)
    · intro h
      refine (h.image (fun k : ℤ => k + n)).subset ?_
      intro k hk
      exact ⟨k - n, by simpa [shift] using hk, sub_add_cancel k n⟩
  · intro x
    let extend (s : Finset ℤ) (f : ↥s → A) (k : ℤ) := if h : k ∈ s then f ⟨k, h⟩ else x k
    refine (Set.countable_iUnion fun s : Finset ℤ => Set.countable_range (extend s)).mono ?_
    intro y hy
    have hf := (charac x y).mp hy
    refine Set.mem_iUnion.mpr ⟨hf.toFinset, fun k => y k, ?_⟩
    funext k
    simp [extend]
