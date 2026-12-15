import OMAStatements.S_mo_362613
import Mathlib

-- Problem: mo-362613
-- Upstream: https://mathoverflow.net/questions/362613
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_362613
open OMA.S_mo_362613

lemma assoc (A B C : Mat2) : (A.mul B).mul C = A.mul (B.mul C) := by
  simp only [Mat2.mul, Mat2.mk.injEq]
  constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]

lemma leftId (A : Mat2) : Mat2.id.mul A = A := by
  simp [Mat2.mul, Mat2.id]

lemma rightId (A : Mat2) : A.mul Mat2.id = A := by
  simp [Mat2.mul, Mat2.id]

lemma basis (A P : Mat2) (w : ℤ) (hp : P.det ≠ 0)
    (he : A.mul P = P.mul (Mat2.diag w 0)) : IsHodgeTate A := by
  let Q : Mat2 := ⟨P.d / P.det, -P.b / P.det, -P.c / P.det, P.a / P.det⟩
  have inv : P.mul Q = Mat2.id ∧ Q.mul P = Mat2.id := by
    simp only [Q, Mat2.mul, Mat2.id, Mat2.mk.injEq]
    repeat' constructor
    all_goals (field_simp; unfold Mat2.det; ring)
  refine ⟨P, Q, w, 0, inv.1, inv.2, ?_⟩
  rw [assoc, he, ← assoc, inv.2, leftId, Int.cast_zero]

lemma distinct (k : ℕ) (A : Mat2) (hk : 1 < k)
    (h : HasHodgeTateSenWeights A k) : IsHodgeTate A := by
  obtain ⟨ht, hd⟩ := h
  unfold Mat2.trace at ht
  unfold Mat2.det at hd
  have hn : A.a + A.d ≠ 0 := by
    rw [ht]
    exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hk))
  by_cases ha : A.a = 0
  · apply basis A ⟨A.b, A.d, A.d, -A.c⟩ ((k : ℤ) - 1)
    · have hdn : A.d ≠ 0 := by simpa [ha] using hn
      change A.b * -A.c - A.d * A.d ≠ 0
      convert mul_ne_zero (neg_ne_zero.mpr hdn) hn using 1
      linear_combination hd
    · simp only [Mat2.mul, Mat2.diag, Mat2.mk.injEq, Int.cast_sub, Int.cast_natCast,
        Int.cast_one, ← ht]
      repeat' constructor
      all_goals first | ring1 | linear_combination -hd | linear_combination hd
  · apply basis A ⟨A.a, -A.b, A.c, A.a⟩ ((k : ℤ) - 1)
    · change A.a * A.a - -A.b * A.c ≠ 0
      convert mul_ne_zero ha hn using 1
      linear_combination -hd
    · simp only [Mat2.mul, Mat2.diag, Mat2.mk.injEq, Int.cast_sub, Int.cast_natCast,
        Int.cast_one, ← ht]
      repeat' constructor
      all_goals first | ring1 | linear_combination -hd | linear_combination hd

lemma square (A : Mat2) (h : HasHodgeTateSenWeights A 1) : A.mul A = Mat2.zero := by
  obtain ⟨ht, hd⟩ := h
  simp [Mat2.trace] at ht
  unfold Mat2.det at hd
  simp only [Mat2.mul, Mat2.zero, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination A.a * ht - hd
  · linear_combination A.b * ht
  · linear_combination A.c * ht
  · linear_combination A.d * ht - hd

lemma finiteZero (A : Mat2) (h : HasHodgeTateSenWeights A 1)
    (hf : HasFiniteMonodromy A) : A = Mat2.zero := by
  have hs := square A h
  simp only [Mat2.mul, Mat2.zero, Mat2.mk.injEq] at hs
  obtain ⟨ha, hb, hc, hd⟩ := hs
  have power (n : ℕ) : (Mat2.id.add A).pow n =
      ⟨1 + n * A.a, n * A.b, n * A.c, 1 + n * A.d⟩ := by
    induction n with
    | zero => simp [Mat2.pow, Mat2.id]
    | succ n ih =>
      rw [Mat2.pow, ih]
      simp only [Mat2.mul, Mat2.add, Mat2.id, Mat2.mk.injEq, Nat.cast_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (n : ℚ) * ha
      · linear_combination (n : ℚ) * hb
      · linear_combination (n : ℚ) * hc
      · linear_combination (n : ℚ) * hd
  obtain ⟨m, hm, he⟩ := hf
  rw [power] at he
  have hm' : (m : ℚ) ≠ 0 := by positivity
  simp [Mat2.id, hm'] at he
  rw [← show Mat2.mk A.a A.b A.c A.d = A from rfl, he.1, he.2.1, he.2.2.1, he.2.2.2]
  rfl

lemma iffZero (A : Mat2) (h : HasHodgeTateSenWeights A 1) :
    IsHodgeTate A ↔ A = Mat2.zero := by
  constructor
  · rintro ⟨P, Q, x, y, hp, _, he⟩
    have hs : (Mat2.diag x y).mul (Mat2.diag x y) = Mat2.zero := by
      rw [← he, assoc, ← assoc P, ← assoc P, hp, leftId, assoc Q A, ← assoc A, square A h]
      simp [Mat2.mul, Mat2.zero]
    simp [Mat2.mul, Mat2.diag, Mat2.zero] at hs
    rw [hs.1, hs.2] at he
    have key := congrArg (fun B => (P.mul B).mul Q) he
    change (P.mul ((Q.mul A).mul P)).mul Q = _ at key
    rw [← assoc P, ← assoc P, hp, leftId, assoc, hp, rightId] at key
    simpa [Mat2.diag, Mat2.mul, Mat2.zero] using key
  · rintro rfl
    exact ⟨Mat2.id, Mat2.id, 0, 0, leftId _, leftId _, by
      rw [leftId, rightId]; simp [Mat2.zero, Mat2.diag]⟩

end OMA.Aux_mo_362613

open OMA.S_mo_362613 OMA.Aux_mo_362613

theorem OMA.solution : type_of% @OMA.S_mo_362613.main := by
  refine ⟨distinct, fun A h hf => (iffZero A h).2 (finiteZero A h hf), iffZero, ?_⟩
  intro hall
  let A : Mat2 := ⟨0, 1, 0, 0⟩
  have h : HasHodgeTateSenWeights A 1 := by
    simp [HasHodgeTateSenWeights, A, Mat2.det, Mat2.trace]
  have he := (iffZero A h).1 (hall A h ⟨rfl, rfl, rfl⟩)
  simp [A, Mat2.zero] at he
