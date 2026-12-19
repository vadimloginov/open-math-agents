import OMAStatements.S_mo_256361
import Mathlib

-- Problem: mo-256361
-- Upstream: https://mathoverflow.net/questions/256361
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol256361
open Polynomial OMA.S_mo_256361

theorem key (R : Type) [CommRing R] [IsDomain R] (a b : S R) :
    u * a + v * b = 0 ↔ ∃ t : S R, a = -v * t ∧ b = u * t := by
  constructor
  · intro h
    have hX : (X : S R) ∣ C X * a := by
      have : C X * a = X * (-b) := by
        simp only [u, v] at h; linear_combination h
      rw [this]; exact Dvd.intro _ rfl
    have hnd : ¬ (X : S R) ∣ C X := by
      rw [X_dvd_iff, coeff_C_zero]; exact X_ne_zero
    rcases (Polynomial.prime_X.dvd_or_dvd hX).resolve_left hnd with ⟨a', ha'⟩
    refine ⟨-a', by simp only [v, ha']; ring, ?_⟩
    subst ha'
    have h2 : (X : S R) * (b + C X * a') = 0 := by
      simp only [u, v] at h; linear_combination h
    have := (mul_eq_zero.mp h2).resolve_left X_ne_zero
    simp only [u]; linear_combination this
  · rintro ⟨t, rfl, rfl⟩; ring

theorem hu (R : Type) [CommRing R] [IsDomain R] : (u : S R) ≠ 0 := by
  simp [u, X_ne_zero]

theorem part2 (R : Type) [CommRing R] [IsDomain R] (f : S R) :
    diag f = 0 ↔ ∃ a b : S R, f = u * a + v * b := by
  constructor
  · intro h
    refine ⟨C (divX (f.coeff 0)), divX f, ?_⟩
    have h1 := X_mul_divX_add f
    have h2 := X_mul_divX_add (f.coeff 0)
    simp only [diag] at h
    rw [h, map_zero, add_zero] at h2
    simp only [u, v]
    conv_lhs => rw [← h1, ← h2]
    simp only [map_mul]; ring
  · rintro ⟨a, b, rfl⟩
    simp [diag, u, v]

end OMA.Sol256361

open Polynomial OMA.S_mo_256361 in
theorem OMA.solution : type_of% @OMA.S_mo_256361.main := by
  intro R _ _
  have hu := OMA.Sol256361.hu R
  refine ⟨fun r => ⟨C (C r), by simp [diag]⟩, OMA.Sol256361.part2 R,
    OMA.Sol256361.key R, ?_, ?_, ?_⟩
  · intro s t h
    simp only [Prod.mk.injEq] at h
    exact mul_left_cancel₀ hu h.2
  · intro a b
    constructor
    · intro h
      obtain ⟨t, h1, h2⟩ := (OMA.Sol256361.key R b (-a)).mp (by linear_combination h)
      exact ⟨-t, by linear_combination -h2, by rw [h1]; ring⟩
    · rintro ⟨t, rfl, rfl⟩; ring
  · rintro ⟨e⟩
    have : Subsingleton {t : S R // u * t = 0 ∧ v * t = 0} := ⟨fun x y => by
      apply Subtype.ext
      rw [(mul_eq_zero.mp x.2.1).resolve_left hu, (mul_eq_zero.mp y.2.1).resolve_left hu]⟩
    exact zero_ne_one (e.injective (Subsingleton.elim _ _))
