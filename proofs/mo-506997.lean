import OMAStatements.S_mo_506997
import Mathlib

-- Problem: mo-506997
-- Upstream: https://mathoverflow.net/questions/506997
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506997.main) := by
  rintro ⟨φ₁, φ₂, h⟩
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_congr (SemidirectProduct.equivProd (φ := φ₂)), Nat.card_prod,
      Nat.card_congr (SemidirectProduct.equivProd (φ := φ₁)), Nat.card_prod,
      nat_card_alternatingGroup, Nat.card_fin, hc] at h
  exact (by decide : (5).factorial / 2 * 2 * 2 ≠ 14400) h
