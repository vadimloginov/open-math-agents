import OMAStatements.S_mo_422360
import Mathlib

-- ID: mo-422360
-- UTC: 2026-12-25T17:17:22Z
-- SHA: 467519cbb1b93f91671ddacd77a94eb9f22b51dc
-- Model: GPT-6

open Polynomial OMA.S_mo_422360

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_422360.main := by
  classical
  have periodic (l : ℕ) [Fact l.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod l))
      (K : Type) [Field K] (f : ZMod l →+* K) (x : K)
      (hx : (A.charpoly.map f).IsRoot x) : ∃ m : ℕ, 0 < m ∧ x ^ (l ^ m) = x := by
    let := f.toAlgebra
    have hi : IsIntegral (ZMod l) x := by
      refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
      rw [← eval_map]
      exact hx
    let S := Algebra.adjoin (ZMod l) ({x} : Set K)
    let : Module.Finite (ZMod l) S := Algebra.finite_adjoin_simple_of_isIntegral hi
    let : Finite S := Module.finite_of_finite (ZMod l)
    let : Fintype S := Fintype.ofFinite S
    let y : S := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
    refine ⟨Module.finrank (ZMod l) S, Module.finrank_pos, ?_⟩
    have hc := Module.card_eq_pow_finrank (K := ZMod l) (V := S)
    rw [ZMod.card] at hc
    rw [← hc]
    let : Field S := Fintype.fieldOfDomain S
    exact congrArg (fun z : S => (z : K)) (FiniteField.pow_card y)
  have descend (l : ℕ) [hp : Fact l.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod l))
      (x : LaurentSeries (ZMod l)) (hx : (extend A).charpoly.IsRoot x) :
      ∃ c : ZMod l, A.charpoly.IsRoot c ∧ x = algebraMap (ZMod l) (LaurentSeries (ZMod l)) c := by
    unfold extend at hx
    rw [Matrix.charpoly_map] at hx
    obtain ⟨m, hm, h⟩ := periodic l n A _ _ x hx
    let f := algebraMap (ZMod l) (LaurentSeries (ZMod l))
    have : CharP (LaurentSeries (ZMod l)) l := charP_of_injective_ringHom f.injective l
    let c := x.coeff 0
    let d := x - f c
    have hd : d ^ (l ^ m) = d := by
      unfold d
      rw [sub_pow_char_pow, h, ← map_pow, ZMod.pow_card_pow]
    have ho : d.order = 0 := by
      have he := congrArg (fun z : LaurentSeries (ZMod l) => z.order) hd
      change (d ^ (l ^ m)).order = d.order at he
      rw [HahnSeries.order_pow, nsmul_eq_mul] at he
      have hn : (1 : ℤ) < ↑(l ^ m) := by exact_mod_cast Nat.one_lt_pow hm.ne' hp.out.one_lt
      exact (mul_eq_zero.mp (show ((↑(l ^ m) : ℤ) - 1) * d.order = 0 by
        rw [sub_mul, one_mul, he, sub_self])).resolve_left (by omega)
    have he : x = f c := by
      apply sub_eq_zero.mp
      apply (HahnSeries.coeff_order_eq_zero (x := d)).mp
      rw [ho]
      unfold d
      rw [show f = HahnSeries.C from Subsingleton.elim _ _, HahnSeries.coeff_sub,
        HahnSeries.C_apply, HahnSeries.coeff_single_same, show c = x.coeff 0 from rfl, sub_self]
    refine ⟨c, ?_, he⟩
    rw [he, IsRoot.def, eval_map_apply] at hx
    exact f.injective (hx.trans (map_zero f).symm)
  refine ⟨?_, ?_⟩
  · intro l hl n A
    refine ⟨Matrix.charpoly_map _ _, ?_, descend l n A⟩
    intro K hK alg x hx
    unfold extend at hx
    rw [Matrix.charpoly_map, map_map] at hx
    exact periodic l n A K _ x hx
  · have hc : frobE.charpoly = X ^ 2 - X + C 2 := by
      rw [Matrix.charpoly_fin_two, show frobE.trace = 1 by decide,
        show frobE.det = 2 by rw [Matrix.det_fin_two]; decide, map_one, one_mul]
    refine ⟨hc, ?_, by decide⟩
    intro x hx
    obtain ⟨c, h, _⟩ := descend 3 2 frobE x hx
    rw [hc, IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_C] at h
    exact (show ∀ z : ZMod 3, z ^ 2 - z + 2 ≠ 0 by decide) c h
