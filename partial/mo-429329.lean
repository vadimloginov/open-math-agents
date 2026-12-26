import OMAStatements.S_mo_429329
import Mathlib
-- ID: mo-429329
-- UTC: 2026-12-26T19:23:34Z
-- SHA: c7194ecfb791337d99b106191a03e4b873501c6c
-- Model: GPT-6
-- Each generator has distinct natural powers, even in characteristic two.
-- It remains to construct the homomorphism and separate general braid words.
open OMA.S_mo_429329

theorem OMA.partial_1 {n p : ℕ} (hp : p.Prime) (g : Generator n) :
    Function.Injective (fun m : ℕ => generatorMatrix p g ^ m) := by
  let : Fact p.Prime := ⟨hp⟩
  let s : PairIndex n :=
    ⟨(⟨g.val, by omega⟩, ⟨g.val + 1, by omega⟩), by exact Nat.lt_succ_self _⟩
  let a : Laurent p := AddMonoidAlgebra.single (2, 1) (-1)
  have col (r : PairIndex n) :
      generatorMatrix p g r s = if r = s then a else 0 := by
    have eq : (r.val.1.val = g.val ∧ r.val.2.val = g.val + 1) ↔ r = s := by
      simp [s, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]
    simp only [generatorMatrix, s, Nat.succ_ne_self, ↓reduceIte, and_self, basisEntry]
    simp only [eq]
    split
    · norm_num [a, pow_two, AddMonoidAlgebra.single_neg, Prod.mk_add_mk]
    · simp
  have diag (m : ℕ) : (generatorMatrix p g ^ m) s s = a ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      simp [col, ih, pow_succ]
  intro i j h
  have e : a ^ i = a ^ j := by rw [← diag, ← diag, show generatorMatrix p g ^ i = generatorMatrix p g ^ j from h]
  simp only [a, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_inj] at e
  rcases e with ⟨he, _⟩ | ⟨hz, _⟩
  · have := congrArg Prod.snd he
    simpa using this
  · exact False.elim ((pow_ne_zero i (neg_ne_zero.mpr one_ne_zero)) hz)
