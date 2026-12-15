import OMAStatements.S_mo_265689
import Mathlib

-- Problem: mo-265689
-- Upstream: https://mathoverflow.net/questions/265689
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_265689
open OMA.S_mo_265689

lemma sum_eq (n : ℕ) (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

lemma entries {n : ℕ} (m : ℤ) (F : Fin n → Fin n → ℤ) :
    (∃ Ψ, matScale m Ψ = F) ↔ ∀ i j, m ∣ F i j := by
  constructor
  · rintro ⟨Ψ, rfl⟩ i j
    exact dvd_mul_right _ _
  · intro h
    exact ⟨fun i j => F i j / m, funext fun i => funext fun j => Int.mul_ediv_cancel' (h i j)⟩

end OMA.Aux_mo_265689

open OMA.S_mo_265689 OMA.Aux_mo_265689

theorem OMA.solution : type_of% @OMA.S_mo_265689.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m F _
    refine ⟨(entries _ _).trans ?_, entries _ _⟩
    constructor
    · intro h v i
      rw [matVec, sum_eq]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h i j) _
    · intro h i j
      simpa [matVec, sum_eq] using h (fun k => if k = j then 1 else 0) i
  · intro n a b F _ _ h
    rw [entries, entries, entries, Nat.cast_mul]
    exact ⟨fun d => ⟨fun i j => dvd_of_mul_right_dvd (d i j),
      fun i j => dvd_of_mul_left_dvd (d i j)⟩,
      fun ⟨u, v⟩ i j => (Nat.isCoprime_iff_coprime.mpr h).mul_dvd (u i j) (v i j)⟩
  · intro P t q h
    dsimp only
    simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero] at h
    refine ⟨?_, ?_, ?_⟩
    · simp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · simp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    intro a m u v X hm ht hq hx
    simp [Mat2.smul, Mat2.sub, Mat2.one] at hx
    have e₁ : P.a11 = m * X.a11 + a := by linarith [hx.1]
    have e₂ := hx.2.1.symm
    have e₃ := hx.2.2.1.symm
    have e₄ : P.a22 = m * X.a22 + a := by linarith [hx.2.2.2]
    have eq : q = m * m * v - a * a + t * a := by linarith
    have et : t = m * u + 2 * a := by linarith
    rw [e₁, e₂, e₃, e₄, eq, et] at h
    simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ (show m * m ≠ 0 by positivity)
    · linear_combination h.1
    · linear_combination h.2.1
    · linear_combination h.2.2.1
    · linear_combination h.2.2.2
  · refine ⟨rfl, rfl, ⟨⟨0, -1, 1, 0⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨X, h⟩
    have e : 2 * X.a21 = 1 := congrArg Mat2.a21 h
    omega
