import OMAStatements.S_mo_289524
import Mathlib

-- Problem: mo-289524
-- Upstream: https://mathoverflow.net/questions/289524
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_289524
open OMA.S_mo_289524

lemma cancelPow {R : Type} [CommRing R] {a b : R} (h : a * b = 1)
    (n : ℕ) {x y : R} (e : a ^ n * x = a ^ n * y) : x = y := by
  have f := congrArg (fun z => b ^ n * z) e
  simpa only [← mul_assoc, ← mul_pow, mul_comm b a, h, one_pow, one_mul] using f

lemma weights {R : Type} [CommRing R]
    (two : ∀ a b : R, 2 * a = 2 * b → a = b)
    (three : ∀ a b : R, 3 * a = 3 * b → a = b)
    {l m r s t a b c d : R} (h : l * m = 1)
    (e : IsWeierstrassTransform l r s t a b c d) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ c = l ^ 4 * a ∧ d = l ^ 6 * b := by
  obtain ⟨hs, ht, hr, hc, hd⟩ := e
  have zero : ∀ z : R, 2 * l ^ 3 * z = 0 → z = 0 := by
    intro z hz
    apply cancelPow h 3
    apply two
    rw [← mul_assoc, hz, mul_zero, mul_zero]
  have es := zero s hs
  have et := zero t ht
  subst s t
  have er : r = 0 := by
    apply cancelPow h 4
    apply three
    simpa [← mul_assoc] using hr
  subst r
  refine ⟨rfl, rfl, rfl, cancelPow h 2 ?_, by simpa using hd⟩
  calc
    _ = l ^ 6 * a := by simpa using hc
    _ = _ := by ring

end OMA.Aux_mo_289524

open OMA.S_mo_289524 OMA.Aux_mo_289524

theorem OMA.solution : type_of% @OMA.S_mo_289524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ two three l m r s t a b c d h e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := weights two three h e
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro x y
      unfold weierstrassPoly
      ring
    · unfold weierstrassDisc
      ring
    · rw [show m ^ 3 = m ^ 2 * m by ring, ← mul_assoc, ← mul_pow, h, one_pow, one_mul]
    · intro f g
      constructor
      · rintro rfl
        rw [mul_left_comm, h, mul_one]
      · rintro rfl
        rw [mul_right_comm, h, one_mul]
  · intro R _ I u v hu
    obtain ⟨inv, diag, comp⟩ := hu
    have rev (i j : I) : v i j = u j i := by
      calc
        _ = v i j * (u i j * u j i) := by rw [comp, diag, mul_one]
        _ = _ := by rw [← mul_assoc, mul_comm (v i j), inv, one_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      unfold IsCocycle cocyclePow
      exact ⟨fun i j => by rw [← mul_pow, inv, one_pow],
        fun i => by rw [diag, one_pow], fun i j p => by rw [← mul_pow, comp]⟩
    · exact ⟨fun i j => by rw [mul_comm, inv], fun i => by rw [rev, diag],
        fun i j k => by rw [rev, rev, rev, mul_comm, comp]⟩
    · simp [IsSection, cocyclePow]
    · intro s t hs ht i j
      simp only [cocyclePow, pow_zero, one_mul]
      rw [hs i j, ht i j, mul_mul_mul_comm, inv, one_mul]
    · intro a b s t hs ht i j
      dsimp only
      rw [hs i j, ht i j, mul_mul_mul_comm]
      simp only [cocyclePow, pow_add]
    · intro k c s t hs ht i j
      dsimp only
      rw [hs i j, ht i j]
      ring
    · intro two three r s t a b e
      have w (i j : I) := (weights two three (inv i j) (e i j)).2.2.2
      refine ⟨fun i j => (w i j).1, fun i j => (w i j).2, ?_⟩
      intro i j
      unfold weierstrassDisc cocyclePow
      dsimp only
      rw [(w i j).1, (w i j).2]
      ring
  · intro R _
    refine ⟨?_, ?_, ?_⟩
    · intro M N t q h
      unfold autFactor at *
      unfold mat2Mul mobiusAct
      linear_combination -(M 1 0 * (N 0 0 * t + N 0 1)) * h
    · intro k l m w v h
      rw [mul_pow, mul_mul_mul_comm, ← mul_pow, mul_comm m l, h, one_pow, one_mul]
    · intro M t q G H
      constructor <;> intro hc <;> simp only [IsWeightSection] <;>
        constructor <;> intro e
      · apply hc
        rw [e, mul_left_comm]
      · rw [e, mul_left_comm]
      · apply hc
        rw [e, mul_left_comm]
      · rw [e, mul_left_comm]
