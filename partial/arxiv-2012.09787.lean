import OMAStatements.S_arxiv_2012_09787
import Mathlib
-- ID: arxiv-2012.09787
-- UTC: 2026-12-22T21:42:40Z
-- Source: 32d53d4a166513c7bcc2be08e59d08d66a4e6fff
-- Model: GPT-6

open OMA.S_arxiv_2012_09787 MvPolynomial

-- The remaining arithmetic input is a Diophantine definition of the
-- image of the integer cast in each number field's ring of integers.
theorem OMA.partial_1 (R : Type) [CommRing R] [CharZero R]
    (hd : IsDiophantineSet R 1 (fun x => ∃ a : ℤ, x 0 = (a : R))) :
    IsDiophantineInterpretableInt R := by
  have eqn {r : ℕ} (p : MvPolynomial (Fin r) R) (S : (Fin r → R) → Prop)
      (hs : ∀ x, S x ↔ eval x p = 0) : IsDiophantineSet R r S := by
    refine ⟨1, 0, fun _ => p, fun x => ?_⟩
    have e (y : Fin 0 → R) : (Fin.append x y : Fin r → R) = x := by
      funext i
      exact Fin.append_left x y i
    rw [hs]
    exact ⟨fun h => ⟨0, fun _ => by rw [e]; exact h⟩,
      fun ⟨y,h⟩ => by simpa only [e] using h 0⟩
  refine ⟨1, _, (fun x y => x 0 = y 0), (fun x y z => x 0 + y 0 = z 0),
    (fun x y z => x 0 * y 0 = z 0), (fun a _ => (a : R)), by decide, hd,
    ?_, ?_, ?_, fun a => ⟨a,rfl⟩, fun _ h => h, fun _ _ => rfl,
    fun _ _ _ _ h => h.symm, fun _ _ _ _ _ _ h k => h.trans k,
    fun _ _ => Int.cast_inj, ?_, ?_⟩
  · apply eqn (X 0 - X 1)
    intro x
    simp only [map_sub, eval_X, sub_eq_zero]
    rfl
  · apply eqn (X 0 + X 1 - X 2)
    intro x
    simp only [map_sub, map_add, eval_X, sub_eq_zero]
    rfl
  · apply eqn (X 0 * X 1 - X 2)
    intro x
    simp only [map_sub, map_mul, eval_X, sub_eq_zero]
    rfl
  · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    constructor
    · intro h
      exact ⟨a,b,c,ha,hb,hc, Int.cast_injective (α := R) (by rw [Int.cast_add, ← ha, ← hb, ← hc]; exact h)⟩
    · rintro ⟨i,j,k,hi,hj,hk,rfl⟩
      rw [hi,hj,hk]
      exact (Int.cast_add i j).symm
  · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    constructor
    · intro h
      exact ⟨a,b,c,ha,hb,hc, Int.cast_injective (α := R) (by rw [Int.cast_mul, ← ha, ← hb, ← hc]; exact h)⟩
    · rintro ⟨i,j,k,hi,hj,hk,rfl⟩
      rw [hi,hj,hk]
      exact (Int.cast_mul i j).symm

theorem OMA.partial_2 :
    IsDiophantineInterpretableInt (NumberField.RingOfIntegers ℚ) := by
  apply OMA.partial_1
  refine ⟨0, 0, Fin.elim0, fun x => ⟨fun _ => ⟨0, fun i => Fin.elim0 i⟩, fun _ => ?_⟩⟩
  refine ⟨Rat.ringOfIntegersEquiv (x 0), ?_⟩
  apply Rat.ringOfIntegersEquiv.injective
  simp
