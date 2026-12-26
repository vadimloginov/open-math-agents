import OMAStatements.S_mo_469657
import Mathlib
-- ID: mo-469657
-- UTC: 2026-12-26T12:31:33Z
-- SHA: d9793753a4f8928ad975f276ed11c9f43367b658
-- Model: GPT-6
-- It suffices to test a subgroup of index coprime to p.
-- Still needed for the quartic family: establish the local power test on such a subgroup.
open scoped NumberField
open OMA.S_mo_469657

theorem OMA.partial_1 (L : Type*) [Field L] [NumberField L] (p : ℕ)
    (H : Subgroup (𝓞 L)ˣ) (hc : Nat.Coprime H.index p) :
    Function.Injective (localUnitMap L p) ↔
      ∀ u ∈ H, (∀ v : primesOver L p,
        Units.map (algebraMap (𝓞 L) (v.val.adicCompletionIntegers L)).toMonoidHom u ∈ powerSubgroup _ p) →
        u ∈ powerSubgroup _ p := by
  let q := QuotientGroup.mk' (powerSubgroup (𝓞 L)ˣ p)
  let m := fun v : primesOver L p =>
    Units.map (algebraMap (𝓞 L) (v.val.adicCompletionIntegers L)).toMonoidHom
  have ev (u : (𝓞 L)ˣ) (v : primesOver L p) :
      localUnitMap L p (q u) v = QuotientGroup.mk (s := powerSubgroup _ p) (m v u) := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    change m v (Quotient.out (q u)) / m v u ∈ _
    rw [← map_div]
    have e : q (Quotient.out (q u)) = q u := Quotient.out_eq _
    obtain ⟨z, hz⟩ := QuotientGroup.eq_iff_div_mem.mp e
    exact ⟨m v z, (map_pow (m v) z p).symm.trans (congrArg (m v) hz)⟩
  constructor
  · intro inj u _ h
    apply (QuotientGroup.eq_one_iff u).mp
    change q u = 1
    rw [← map_one q]
    apply inj
    funext v
    rw [ev, ev, map_one]
    exact (QuotientGroup.eq_one_iff _).mpr (h v)
  · intro test x y he
    let a := Quotient.out x
    let b := Quotient.out y
    have ax : q a = x := Quotient.out_eq _
    have byy : q b = y := Quotient.out_eq _
    rw [← ax, ← byy] at he ⊢
    rw [← div_eq_one, ← map_div, ← orderOf_eq_one_iff]
    apply Nat.eq_one_of_dvd_one
    rw [← hc.gcd_eq_one]
    apply Nat.dvd_gcd <;> rw [orderOf_dvd_iff_pow_eq_one, ← map_pow]
    · apply (QuotientGroup.eq_one_iff _).mpr
      apply test _ (H.pow_index_mem _)
      intro v
      have e := congrFun he v
      rw [ev, ev] at e
      change m v ((a / b) ^ H.index) ∈ _
      rw [map_pow, map_div]
      exact Subgroup.pow_mem _ (QuotientGroup.eq_iff_div_mem.mp e) _
    · exact (QuotientGroup.eq_one_iff _).mpr ⟨a / b, rfl⟩
#print axioms OMA.partial_1
