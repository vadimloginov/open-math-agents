import OMAStatements.S_mo_450153
import Mathlib

-- Problem: mo-450153
-- Upstream: https://mathoverflow.net/questions/450153
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_450153 in
theorem OMA.solution : type_of% @OMA.S_mo_450153.main := by
  intro α n
  let E₀ : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun o => Option.elim o 0 Fin.succ
      invFun := fun j => Fin.cases none some j
      left_inv := fun o => by cases o <;> simp
      right_inv := fun j => by refine Fin.cases ?_ ?_ j <;> simp }
  let E : Option (Fin n) ≃ ZMod (n + 1) := E₀
  have E0 : E none = 0 := rfl
  let Ψ : (α ≃ Fin n) → CyclicOrder α n := fun f =>
    Quotient.mk (cyclicSetoid α n) ((Equiv.optionCongr f).trans E)
  have hinj : Function.Injective Ψ := by
    intro f g h
    obtain ⟨c, hc⟩ := Quotient.exact h
    have c0 : c = 0 := by
      have := hc none
      simp only [Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none] at this
      rw [E0] at this
      simpa using this.symm
    subst c0
    ext a
    have := hc (some a)
    simp only [Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some, add_zero] at this
    have := E.injective this
    simp at this
    rw [this]
  have hsurj : Function.Surjective Ψ := by
    intro q
    induction q using Quotient.inductionOn with
    | h e =>
      let e' := e.trans (Equiv.addRight (-e none))
      let g := e'.trans E.symm
      have hg : g none = none := by
        show E.symm (e none + -e none) = none
        rw [add_neg_cancel, ← E0]; simp
      refine ⟨Equiv.removeNone g, Quotient.sound ⟨e none, fun x => ?_⟩⟩
      have key : Equiv.optionCongr (Equiv.removeNone g) = g := by
        ext1 y
        cases y with
        | none => simp [hg]
        | some a =>
          simp only [Equiv.optionCongr_apply, Option.map_some]
          cases h : g (some a) with
          | none => rw [← hg] at h; cases g.injective h
          | some b => rw [Equiv.removeNone_some _ ⟨b, h⟩]; simp [h]
      show e x = E (Equiv.optionCongr (Equiv.removeNone g) x) + e none
      rw [key]
      show e x = E (E.symm (e x + -e none)) + e none
      simp
  refine ⟨(Equiv.ofBijective Ψ ⟨hinj, hsurj⟩).symm, fun σ q => ?_⟩
  rw [Equiv.symm_apply_eq]
  obtain ⟨f, rfl⟩ := hsurj q
  have : (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩).symm (Ψ f) = f :=
    (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩).symm_apply_apply f
  rw [this]
  show actCyclic σ (Ψ f) = Ψ (σ.symm.trans f)
  apply Quotient.sound
  refine ⟨0, fun x => ?_⟩
  cases x <;> simp [actLinear]
