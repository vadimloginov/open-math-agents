import OMAStatements.S_mo_182674
import Mathlib
-- ID: mo-182674
-- UTC: 2026-12-22T14:34:01Z
-- SHA: 9deb96a7c303f69d4863e60d862f40104e2b9e57
-- Model: unknown

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro ζ hζ
  have hp : Nat.Prime 257 := by norm_num
  let : Fact (Nat.Prime 257) := ⟨hp⟩
  have hi : IsIntegral ℚ ζ := (hζ.isIntegral (by decide)).tower_top
  let : IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
    change IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  let e := IsCyclotomicExtension.autEquivPow (IntermediateField.adjoin ℚ {ζ})
    (Polynomial.cyclotomic.irreducible_rat (show 0 < 257 by decide))
  refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]
