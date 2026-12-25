import OMAStatements.S_mo_458218
import Mathlib
-- ID: mo-458218
-- UTC: 2026-12-25T20:59:07Z
-- SHA: e819aa99d925a7e2eea6e5be6c2ae9a2e0a99630
-- Model: GPT-6

open OMA.S_mo_458218 Filter Topology

open Polynomial

-- It remains to establish polynomiality for m ≥ 2 and uniform bounds
-- for the n+1 indicated plurigenera from the geometric assumptions.
theorem OMA.partial_1 {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (A : ℕ → Atlas n Y) (h : ℕ → ℕ → ℕ)
    (hp : ∀ i m, Plurigenus (A i) m (h i m))
    (P : ℕ → Polynomial ℝ) (hd : ∀ i, (P i).degree = n)
    (he : ∀ i (m : ℕ), 2 ≤ m → (P i).eval (m : ℝ) = h i m)
    (B : ℕ) (hb : ∀ i (j : Fin (n+1)), h i (j.val + 2) ≤ B) :
    ∃ C : ℝ, ∀ i, ∃ v : ℝ, CanonicalVolume (A i) v ∧ v ≤ C := by
  classical
  let code : ℕ → Fin (n+1) → Fin (B+1) :=
    fun i j => ⟨h i (j.val + 2), Nat.lt_succ_of_le (hb i j)⟩
  let vol := fun i => (n.factorial : ℝ) * (P i).leadingCoeff
  obtain ⟨C, hC⟩ := (Set.finite_range (vol ∘ Function.invFun code)).bddAbove
  refine ⟨C, fun i => ⟨vol i, ⟨h i, hp i, ?_⟩, ?_⟩⟩
  · have t := (P i).div_tendsto_atTop_leadingCoeff_div_of_degree_eq
      ((X : Polynomial ℝ) ^ n) (by rw [hd, degree_X_pow])
    simp only [eval_pow, eval_X, leadingCoeff_X_pow, div_one] at t
    apply ((t.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
      (n.factorial : ℝ)).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    simp only [Function.comp_apply, he i m hm, mul_div_assoc]
  · let k := Function.invFun code (code i)
    have hk : code k = code i := Function.invFun_eq ⟨i, rfl⟩
    let x := fun j : Fin (n+1) => ((j.val + 2 : ℕ) : ℝ)
    have hx : Function.Injective x := by
      intro a b hab
      simp [x] at hab
      exact Fin.ext hab
    have e : P k = P i := by
      apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hx.injOn
      · rw [hd, Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self n
      · rw [hd, Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self n
      intro j _
      unfold x
      rw [he k (j.val + 2) (by omega), he i (j.val + 2) (by omega)]
      exact congrArg Nat.cast (congrArg Fin.val (congrFun hk j))
    have ev : vol k = vol i := by unfold vol; rw [e]
    rw [← ev]
    exact hC (Set.mem_range_self (f := vol ∘ Function.invFun code) (code i))

#print axioms OMA.partial_1
