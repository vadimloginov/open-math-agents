import OMAStatements.S_mo_368381
import Mathlib

-- Problem: mo-368381
-- Upstream: https://mathoverflow.net/questions/368381
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter

theorem OMA.solution : type_of% @OMA.S_mo_368381.main := by
  intro U hU
  rw [Nat.cofinite_eq_atTop] at hU
  let e : ℝ →+* Germ (U : Filter ℕ) ℝ :=
    { toFun := fun r => Germ.const r
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have large (r : ℝ) : ∀ᶠ (n : ℕ) in (U : Filter ℕ), r < (n : ℝ) := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact ((eventually_ge_atTop k).filter_mono hU).mono fun n hn =>
      hk.trans_le (Nat.cast_le.mpr hn)
  let w : Germ (U : Filter ℕ) ℝ := Germ.ofFun fun n : ℕ => (n : ℝ)
  have hw (r : ℝ) : e r < w :=
    Germ.coe_lt.mpr (large r)
  refine ⟨e, fun _ _ h => Germ.const_lt h, ?_, ?_, w, hw⟩
  · intro hs
    obtain ⟨r, hr⟩ := hs w
    exact (hw r).ne hr
  · refine ⟨Germ.ofFun (fun n : ℕ => (n : ℝ)⁻¹), Germ.coe_pos.mpr ?_, ?_⟩
    · exact (large 0).mono fun _ hn => inv_pos.mpr hn
    · intro r hr
      apply Germ.coe_lt.mpr
      exact (large r⁻¹).mono fun n hn => by
        simpa using (inv_lt_inv₀ ((inv_pos.mpr hr).trans hn) (inv_pos.mpr hr)).mpr hn
