import OMAStatements.S_mo_411889
import Mathlib

-- Problem: mo-411889
-- Upstream: https://mathoverflow.net/questions/411889
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux411889
open OMA.S_mo_411889

lemma R_eq {F : Type*} [Field F] (x : Fin 2 → F) (t : F) (c e : ℕ) :
    R x t ![c, e] = (x 0 ^ c * x 1 ^ e * (x 0 - t * x 1) - x 1 ^ c * x 0 ^ e * (x 1 - t * x 0))
      / (x 0 - x 1) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  unfold R
  rw [h, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]
  rw [← neg_sub (x 0) (x 1), div_neg]
  ring

lemma D_eq {F : Type*} [Field F] (x : Fin 2 → F) (t : F) (hxy : x 0 ≠ x 1) (a b : ℕ) :
    R x t ![a, b + 1] - t * R x t ![b + 1, a] = -(R x t ![b, a + 1] - t * R x t ![a + 1, b]) := by
  have h1 : x 0 - x 1 ≠ 0 := sub_ne_zero.2 hxy
  rw [R_eq, R_eq, R_eq, R_eq]
  field_simp
  ring

lemma key {F : Type*} [Field F] (x : Fin 2 → F) (t : F) (hxy : x 0 ≠ x 1) (ht : 1 + t ≠ 0) :
    ∀ n a b : ℕ, a < b → b - a ≤ n →
      R x t ![a, b] = t * R x t ![b, a] - (1 - t ^ 2) *
        ∑ j ∈ Finset.range ((b - a) / 2),
          t ^ j * (if b - a = 2 * j + 2 then (1 + t)⁻¹ else 1) * R x t ![b - 1 - j, a + 1 + j] := by
  have h1 : x 0 - x 1 ≠ 0 := sub_ne_zero.2 hxy
  intro n
  induction n with
  | zero => intro a b hab hn; omega
  | succ n ih =>
    intro a b hab hn
    rcases (by omega : b = a + 1 ∨ b = a + 2 ∨ a + 3 ≤ b) with rfl | rfl | h3
    · have h0 : (a + 1 - a) / 2 = 0 := by omega
      rw [h0, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, R_eq, R_eq]
      field_simp
      ring
    · have h0 : (a + 2 - a) / 2 = 1 := by omega
      have h2 : a + 2 - 1 - 0 = a + 1 := by omega
      rw [h0, Finset.sum_range_one, if_pos (by omega), h2, Nat.add_zero, R_eq, R_eq, R_eq]
      field_simp
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 3 := ⟨b - a - 3, by omega⟩
      have hi := ih (a + 1) (a + k + 2) (by omega) (by omega)
      have hm : (a + k + 3 - a) / 2 = (a + k + 2 - (a + 1)) / 2 + 1 := by omega
      have hD := D_eq x t hxy a (a + k + 2)
      rw [hm, Finset.sum_range_succ', if_neg (by omega)]
      have h2 : a + k + 3 - 1 - 0 = a + k + 2 := by omega
      rw [h2, Nat.add_zero]
      have hsum : ∑ j ∈ Finset.range ((a + k + 2 - (a + 1)) / 2),
            t ^ (j + 1) * (if a + k + 3 - a = 2 * (j + 1) + 2 then (1 + t)⁻¹ else 1) *
              R x t ![a + k + 3 - 1 - (j + 1), a + 1 + (j + 1)]
          = t * ∑ j ∈ Finset.range ((a + k + 2 - (a + 1)) / 2),
            t ^ j * (if a + k + 2 - (a + 1) = 2 * j + 2 then (1 + t)⁻¹ else 1) *
              R x t ![a + k + 2 - 1 - j, a + 1 + 1 + j] := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have e1 : a + k + 3 - 1 - (j + 1) = a + k + 2 - 1 - j := by omega
        have e2 : a + 1 + (j + 1) = a + 1 + 1 + j := by omega
        have e3 : (a + k + 3 - a = 2 * (j + 1) + 2) ↔ (a + k + 2 - (a + 1) = 2 * j + 2) := by omega
        rw [e1, e2]
        simp only [e3]
        ring
      rw [hsum]
      linear_combination hD + t * hi

end OMA.Aux411889

theorem OMA.solution : type_of% @OMA.S_mo_411889.main := by
  intro F _ x t hxy ht a b hab
  exact OMA.Aux411889.key x t hxy ht (b - a) a b hab le_rfl
