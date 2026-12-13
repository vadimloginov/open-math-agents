import OMAStatements.S_mo_322474
import Mathlib

-- Problem: mo-322474
-- Upstream: https://mathoverflow.net/questions/322474
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_322474

theorem OMA.solution : type_of% @OMA.S_mo_322474.main := by
  intro M N _ _ T hT
  have symm₂ (x y : M) : cr2 T x y = cr2 T y x := by
    unfold cr2
    rw [add_comm x y]
    abel
  have hz (y : M) : cr2 T 0 y = 0 := by simp [cr2, hT]
  have diff (x y z : M) :
      cr3 T x y z = cr2 T (x + y) z - (cr2 T x z + cr2 T y z) := by
    unfold cr3 cr2
    abel
  have left (h : ∀ x y z, cr3 T x y z = 0) (x y z : M) :
      cr2 T (x + y) z = cr2 T x z + cr2 T y z :=
    sub_eq_zero.mp ((diff x y z).symm.trans (h x y z))
  refine ⟨⟨?_, ?_⟩, ⟨symm₂, ?_, hz⟩, ?_⟩
  · intro h x y z
    rw [diff, h.1, sub_self]
  · intro h
    refine ⟨left h, fun x y z => ?_⟩
    rw [symm₂ x, left h, symm₂ y x, symm₂ z x]
  · intro x
    rw [symm₂, hz]
  · intro h n x
    have mul (k : ℕ) : cr2 T (k • x) x = k • cr2 T x x := by
      induction k with
      | zero => simp [hz]
      | succ k ih => rw [succ_nsmul, left h, ih, succ_nsmul]
    induction n with
    | zero => simp [hT]
    | succ n ih =>
      have step : T (n • x + x) = T (n • x) + T x + cr2 T (n • x) x := by
        unfold cr2
        abel
      rw [succ_nsmul, step, ih, mul, succ_nsmul, Nat.choose_succ_succ,
        Nat.choose_one_right, add_smul]
      abel
