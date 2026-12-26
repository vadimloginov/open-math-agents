import OMAStatements.S_mo_121010
import Mathlib
-- ID: mo-121010
-- UTC: 2026-12-26T13:36:28Z
-- SHA: aff34ee9d5104f42dccfdceba3052cb1a037ee2f
-- Model: GPT-6
-- Following Chernikov's inverse Abel function approach. Missing: construct the
-- expansion, establish o-minimality, graph definability and the initial bound.
open Filter OMA.S_mo_121010

theorem OMA.partial_1 (D : ∀ n : ℕ, Set (Set (Fin n → ℝ))) (f : ℝ → ℝ)
    (hd : IsExpansionOfRealField D) (ho : IsOMinimal D)
    (hg : {x : Fin 2 → ℝ | f (x 0) = x 1} ∈ D 2)
    (hr : ∀ᶠ x in atTop, f (x + 1) = Real.exp (f x) - 1)
    (hb : ∀ c : ℝ, ∀ᶠ x in atTop, x + c < f x) :
    type_of% @OMA.S_mo_121010.main := by
  refine ⟨D, f, hd, ho, hg, ?_⟩
  have aux (k : ℕ) (c : ℝ) : ∀ᶠ x in atTop, Real.exp^[k] (x + c) + 1 < f x := by
    induction k generalizing c with
    | zero => simpa [add_assoc] using hb (c + 1)
    | succ k ih =>
      obtain ⟨a, ha⟩ := eventually_atTop.1 (ih (c + 1))
      obtain ⟨b, hb'⟩ := eventually_atTop.1 hr
      filter_upwards [eventually_ge_atTop (a + 1), eventually_ge_atTop (b + 1),
        eventually_ge_atTop (1 - c)] with x hx hy hz
      have h := ha (x - 1) (by linarith)
      rw [show x - 1 + (c + 1) = x + c by ring] at h
      have e := hb' (x - 1) (by linarith)
      rw [sub_add_cancel] at e
      rw [e, Function.iterate_succ_apply']
      have m : 1 ≤ Real.exp^[k] (x + c) := by
        exact le_trans (by linarith : 1 ≤ x + c)
          (Function.id_le_iterate_of_id_le (fun t => by change t ≤ Real.exp t; linarith [Real.add_one_le_exp t]) k (x + c))
      have u := Real.exp_lt_exp.mpr h
      rw [Real.exp_add] at u
      nlinarith [Real.add_one_le_exp (Real.exp^[k] (x + c)), Real.add_one_le_exp 1]
  intro k
  filter_upwards [aux k 0] with x h
  rw [add_zero] at h
  linarith

