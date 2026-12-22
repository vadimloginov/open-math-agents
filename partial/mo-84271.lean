import OMAStatements.S_mo_84271
import Mathlib
-- ID: mo-84271
-- UTC: 2026-12-22T21:12:49Z
-- SHA: 848dbb29516757cd356b488decb2950df866d8f9
-- Model: GPT-6
-- Remaining: the limiting law of the log of the multiplicity product
-- under the uniform measure on partitions (ones implicit).
open OMA.S_mo_84271

theorem OMA.partial_1 (n : ℕ) (x : ℝ) :
    let P := {m : Multiset ℕ // m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a}
    let z := fun m : Multiset ℕ => (n - m.sum).factorial * m.prod *
      (∏ j ∈ m.toFinset, (m.count j).factorial)
    cdf n x = (Nat.card {m : P //
      (Real.log (z m.val : ℝ) - scale n * (Real.log (scale n))^2) /
      (scale n * Real.log (scale n)) ≤ x} : ℝ) / Nat.card P := by
  classical
  intro P z
  have ex (m : P) : ∃ g : Equiv.Perm (Fin n), g.cycleType = m.val :=
    (Equiv.Perm.exists_with_cycleType_iff _).mpr (by simpa using m.property)
  choose g hg using ex
  let f : P → Classes n := fun m => ConjClasses.mk (g m)
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      have e := Equiv.Perm.isConj_iff_cycleType_eq.mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (show ConjClasses.mk (g a) = ConjClasses.mk (g b) from h))
      exact Subtype.ext (by rwa [hg, hg] at e)
    · intro c
      obtain ⟨s,rfl⟩ := ConjClasses.mk_surjective c
      have hs := (Equiv.Perm.exists_with_cycleType_iff (Fin n) (m := s.cycleType)).mp ⟨s,rfl⟩
      let m : P := ⟨s.cycleType, by simpa using hs⟩
      exact ⟨m, ConjClasses.mk_eq_mk_iff_isConj.mpr
        (Equiv.Perm.isConj_iff_cycleType_eq.mpr (hg m))⟩
  let e := Equiv.ofBijective f bij
  unfold cdf
  congr 1
  · apply congrArg Nat.cast
    symm
    apply Nat.card_congr
    apply Equiv.subtypeEquiv e
    intro m
    have hc : classSize (e m) = Nat.card {s | IsConj (g m) s} := by
      unfold classSize
      change Nat.card {s : Equiv.Perm (Fin n) // ConjClasses.mk s = ConjClasses.mk (g m)} = _
      apply Nat.card_congr
      exact Equiv.subtypeEquiv (Equiv.refl _) (fun s => ConjClasses.mk_eq_mk_iff_isConj.trans isConj_comm)
    have h : classSize (e m) * z m.val = n.factorial := by
      rw [hc]
      simpa only [Fintype.card_fin, hg, z] using Equiv.Perm.card_isConj_mul_eq (g m)
    have hp : (classSize (e m) : ℝ) ≠ 0 := by
      exact_mod_cast left_ne_zero_of_mul (by rw [h]; exact Nat.factorial_ne_zero n : classSize (e m) * z m.val ≠ 0)
    have hr : (n.factorial : ℝ) / classSize (e m) = z m.val := by
      apply (div_eq_iff hp).mpr
      exact_mod_cast h.symm.trans (mul_comm _ _)
    simp only [statistic, hr]
  · exact congrArg Nat.cast (Nat.card_congr e.symm)
