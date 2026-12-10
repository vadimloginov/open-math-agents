import OMAStatements.S_mo_211336
import Mathlib

-- Problem: mo-211336
-- Upstream: https://mathoverflow.net/questions/211336
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_211336

lemma nat_id (M i : ℕ) :
    Nat.choose (2 * M + 2) (i + 1) * (i + 1) * (2 * M + 1 - i) =
      (2 * M + 2) * (2 * M + 1) * Nat.choose (2 * M) i := by
  have h1 : (2 * M + 2) * Nat.choose (2 * M + 1) i = Nat.choose (2 * M + 2) (i + 1) * (i + 1) :=
    Nat.add_one_mul_choose_eq (2 * M + 1) i
  have h2 : Nat.choose (2 * M) i * (2 * M + 1) = Nat.choose (2 * M + 1) i * (2 * M + 1 - i) :=
    Nat.choose_mul_succ_eq (2 * M) i
  calc _ = (2 * M + 2) * (Nat.choose (2 * M + 1) i * (2 * M + 1 - i)) := by rw [← h1]; ring
    _ = (2 * M + 2) * (Nat.choose (2 * M) i * (2 * M + 1)) := by rw [h2]
    _ = _ := by ring

end OMA.Aux_mo_211336

theorem OMA.solution : type_of% @OMA.S_mo_211336.main := by
  intro m k hm hk1 hk2
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hj : ((((M + 1 : ℕ) : ℤ) + k).toNat : ℤ) = (M : ℤ) + 1 + k := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  generalize ((((M + 1 : ℕ) : ℤ) + k).toNat) = j at hj ⊢
  push_cast at hk1 hk2 ⊢
  rcases j with _ | i
  · have hk : k = -((M : ℤ) + 1) := by push_cast at hj; omega
    subst hk
    refine ⟨-(M : ℤ), ?_⟩
    simp only [Nat.choose_zero_right, Nat.cast_one]
    ring
  · have hk : k = (i : ℤ) - M := by push_cast at hj; omega
    have hi : i ≤ 2 * M + 1 := by omega
    subst hk
    have key := OMA.Aux_mo_211336.nat_id M i
    have keyZ : ((Nat.choose (2 * M + 2) (i + 1) : ℕ) : ℤ) * ((i : ℤ) + 1) *
        (2 * (M : ℤ) + 1 - i) = (2 * (M : ℤ) + 2) * (2 * M + 1) * (Nat.choose (2 * M) i : ℤ) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) key
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_sub (show i ≤ 2 * M + 1 from hi)] at this
      linarith
    have e : 2 * (M + 1) = 2 * M + 2 := by ring
    rw [e]
    refine ⟨4 * ((M : ℤ) + 1) * (Nat.choose (2 * M) i : ℤ) -
      (M : ℤ) * (Nat.choose (2 * M + 2) (i + 1) : ℤ), ?_⟩
    linear_combination 2 * keyZ
