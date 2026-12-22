import OMAStatements.S_mo_173722
import Mathlib

-- ID: mo-173722
-- UTC: 2026-12-22T15:00:30Z
-- Source: b99b570af49b66592dcc5cda338906d5370ff12c
-- Upstream: 301d692683ae59f4894b6a117f6bc3d223db6d6b
-- Model: GPT-6
-- It remains to exhibit a nonzero polynomial linear relation among the
-- dilated Witt digit sequences below, or prove that none exists.

open OMA.S_mo_173722
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem OMA.partial_1 :
    IsAlgebraic (Polynomial (ZMod 5)) digitSeries ↔
      ¬ LinearIndependent (Polynomial (ZMod 5))
        (fun i : ℕ => digitSeries ^ (5 ^ i : ℕ)) := by
  let R := Polynomial (ZMod 5)
  constructor
  · intro h hl
    obtain ⟨c, hc, hi⟩ := h.exists_integral_multiple
    let B := Algebra.adjoin R ({c • digitSeries} : Set (PowerSeries (ZMod 5)))
    let : Module.Finite R B := Algebra.finite_adjoin_simple_of_isIntegral hi
    let z : B := ⟨c • digitSeries, Algebra.subset_adjoin (Set.mem_singleton _)⟩
    apply Module.Finite.not_linearIndependent_of_infinite (R := R)
      (fun i : ℕ => z ^ (5 ^ i : ℕ))
    apply LinearIndependent.of_comp B.val.toLinearMap
    rw [linearIndependent_iff']
    intro s g he i hi'
    change ∑ j ∈ s, g j • ((c • digitSeries) ^ (5 ^ j : ℕ)) = 0 at he
    simp_rw [_root_.smul_pow, smul_smul] at he
    exact (mul_eq_zero.mp ((linearIndependent_iff'.mp hl) s
      (fun j => g j * c ^ (5 ^ j : ℕ)) he i hi')).resolve_right (pow_ne_zero _ hc)
  · intro h
    by_contra ht
    apply h
    have hinj := transcendental_iff_injective.mp
      (show Transcendental R digitSeries from ht)
    have hl := (basisMonomials R).linearIndependent.map'
      (aeval (R := R) digitSeries).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    have hm := hl.comp (fun i : ℕ => (5 : ℕ) ^ i)
      (pow_right_strictMono₀ (by decide : 1 < (5 : ℕ))).injective
    simpa [Function.comp_def, coe_basisMonomials, monomial_one_right_eq_X_pow] using hm

theorem OMA.partial_2 :
    IsAlgebraic (Polynomial (ZMod 5)) digitSeries ↔
      ¬ LinearIndependent (Polynomial (ZMod 5))
        (fun i : ℕ => PowerSeries.mk fun n =>
          if (5 : ℕ) ^ i ∣ n then
            (2 : WittVector 5 (ZMod 5)).coeff (n / 5 ^ i) else 0) := by
  rw [OMA.partial_1]
  apply iff_of_eq
  apply congrArg Not
  congr 1
  funext i
  have he := MvPowerSeries.map_iterateFrobenius_expand 5 (by decide)
    (σ := Unit) (R := ZMod 5) digitSeries i
  have hid : iterateFrobenius (ZMod 5) 5 i = RingHom.id _ := Subsingleton.elim _ _
  rw [hid, MvPowerSeries.map_id, RingHom.id_apply] at he
  rw [← he]
  change PowerSeries.expand (5 ^ i) _ digitSeries = _
  ext n
  simp [PowerSeries.coeff_expand, digitSeries]

