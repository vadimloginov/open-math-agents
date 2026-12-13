import OMAStatements.S_mo_361465
import Mathlib

-- Problem: mo-361465
-- Upstream: https://mathoverflow.net/questions/361465
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_361465

open OMA.S_mo_361465

variable {M : Type} (A : FullPA M)

def count : ℕ → M
  | 0 => A.zero
  | n + 1 => A.succ (count n)

theorem bij : Function.Bijective (count A) := by
  constructor
  · intro m
    induction m with
    | zero =>
      intro n h
      cases n with
      | zero => rfl
      | succ n => exact (A.succ_ne_zero (count A n) h.symm).elim
    | succ m ih =>
      intro n h
      cases n with
      | zero => exact (A.succ_ne_zero (count A m) h).elim
      | succ n => exact congrArg Nat.succ (ih (A.succ_injective h))
  · apply A.induction (Set.range (count A))
    · exact ⟨0, rfl⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, rfl⟩

noncomputable def enumPA : ℕ ≃ M := Equiv.ofBijective _ (bij A)

end OMA.Aux_mo_361465

open OMA.Aux_mo_361465 in
theorem OMA.solution : type_of% @OMA.S_mo_361465.main := by
  intro M N A B
  constructor
  · let e := (enumPA A).symm.trans (enumPA B)
    have hc (n : ℕ) : e (count A n) = count B n := by
      change enumPA B ((enumPA A).symm (enumPA A n)) = enumPA B n
      rw [Equiv.symm_apply_apply]
    have hz : e A.zero = B.zero := hc 0
    have hs (x : M) : e (A.succ x) = B.succ (e x) := by
      obtain ⟨n, rfl⟩ := (bij A).2 x
      rw [hc]
      exact hc (n + 1)
    have ha (x y : M) : e (A.add x y) = B.add (e x) (e y) := by
      refine A.induction {z | e (A.add x z) = B.add (e x) (e z)} ?_ ?_ y
      · simp only [Set.mem_ofPred_eq, A.add_zero, hz, B.add_zero]
      · intro z ih
        simp only [Set.mem_ofPred_eq] at ih ⊢
        rw [A.add_succ, hs, ih, hs, B.add_succ]
    refine ⟨⟨e, hz, hs, ha, ?_⟩⟩
    intro x y
    refine A.induction {z | e (A.mul x z) = B.mul (e x) (e z)} ?_ ?_ y
    · simp only [Set.mem_ofPred_eq, A.mul_zero, hz, B.mul_zero]
    · intro z ih
      simp only [Set.mem_ofPred_eq] at ih ⊢
      rw [A.mul_succ, ha, ih, hs, B.mul_succ]
  · intro f g
    apply A.induction {x | f.toEquiv x = g.toEquiv x}
    · exact f.map_zero.trans g.map_zero.symm
    · intro x ih
      exact (f.map_succ x).trans ((congrArg B.succ ih).trans (g.map_succ x).symm)
