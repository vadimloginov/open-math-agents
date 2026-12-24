import OMAStatements.S_mo_107817
import Mathlib
-- mo-107817
-- 2026-12-24T11:16:47Z
-- ff897eb1b1417b8955668105c5b4b14dc5db8dae
-- Model: GPT-6
-- It remains to bound translation energies uniformly in the tame family.
open OMA.S_mo_107817

theorem OMA.partial_1 {G : Type} [Group G] [inst : Fintype G] {k : ℕ}
    (g : Fin k → G) (c : ℝ)
    (bound : ∀ f : G → ℝ, ∑ x, f x = 0 → ∀ y : G,
      c * ∑ x, (f (x * y) - f x)^2 ≤
        ∑ i, ∑ x, (f (x * g i) - f x)^2) :
    HasSpectralGap g (2*c) := by
  unfold HasSpectralGap
  rw [show Fintype.ofFinite G = inst from Subsingleton.elim _ _]
  intro f hf
  let E := ∑ i, ∑ x, (f (x * g i) - f x)^2
  have B : ∑ y : G, c * ∑ x, (f (x * y) - f x)^2 ≤ ∑ _y : G, E :=
    Finset.sum_le_sum fun y _ => bound f hf y
  have H (x : G) : ∑ y, (f (x * y) - f x)^2 =
      (∑ z, (f z)^2) + Fintype.card G * (f x)^2 := by
    rw [show (∑ y, (f (x * y) - f x)^2) = ∑ z, (f z - f x)^2 from
      Equiv.sum_comp (Equiv.mulLeft x) (fun z => (f z - f x)^2)]
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hf, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [← Finset.mul_sum, Finset.sum_comm] at B
  simp only [H, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at B
  change 2*c * (∑ x, (f x)^2) ≤ E
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card G by positivity)
  linarith
