import OMAStatements.S_mo_442780
import Mathlib

-- Problem: mo-442780
-- Upstream: https://mathoverflow.net/questions/442780
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_442780

lemma orbit {M : Type*} [Monoid M] (u : Mˣ) :
    (Set.range fun n : ℕ => (u : M) ^ n).Finite ↔ ∃ n : ℕ, 0 < n ∧ (u : M) ^ n = 1 := by
  constructor
  · intro h
    have hu : IsOfFinOrder u := by
      by_contra hn
      apply Set.infinite_range_of_injective _ h
      intro i j hij
      apply (injective_pow_iff_not_isOfFinOrder.mpr hn)
      exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using hij)
    obtain ⟨n, hn, he⟩ := hu.exists_pow_eq_one
    exact ⟨n, hn, by simpa using congrArg Units.val he⟩
  · intro h
    exact (isOfFinOrder_iff_pow_eq_one.mpr h).finite_powers

noncomputable def rot (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos x, -Real.sin x; Real.sin x, Real.cos x]

lemma powers (x : ℝ) (n : ℕ) : rot x ^ n = rot (n * x) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma period (θ : ℝ) :
    (∃ n : ℕ, 0 < n ∧ rot (2 * θ) ^ n = 1) ↔ ∃ q : ℚ, θ = (q : ℝ) * Real.pi := by
  simp_rw [powers]
  constructor
  · rintro ⟨n, hn, he⟩
    have hc : Real.cos (n * (2 * θ)) = 1 := by
      simpa [rot] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) he
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hc
    refine ⟨(k : ℚ) / n, ?_⟩
    push_cast
    field_simp
    linarith
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, q.den_pos, ?_⟩
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have he : (q.den : ℝ) * (2 * ((q : ℝ) * Real.pi)) = q.num * (2 * Real.pi) := by
      rw [Rat.cast_def]
      field_simp
    have hs : Real.sin (q.num * (2 * Real.pi)) = 0 := by
      convert Real.sin_int_mul_pi (q.num * 2) using 2
      push_cast
      ring
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, hs, Real.cos_int_mul_two_pi]

end OMA.Aux_mo_442780

open OMA.Aux_mo_442780

theorem OMA.solution : type_of% @OMA.S_mo_442780.main := by
  intro θ R0 Rθ
  have h0 : R0 * R0 = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [R0]
  have ht : Rθ * Rθ = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Rθ, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
  have hp : Rθ * R0 = rot (2 * θ) := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Rθ, R0, rot]
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := Units.mk Rθ Rθ ht ht * Units.mk R0 R0 h0 h0
  have h := period θ
  rw [← hp] at h
  exact ⟨h0, ht, (orbit u).trans h, h⟩
