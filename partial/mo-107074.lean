import OMAStatements.S_mo_107074

-- ID: mo-107074
-- UTC: 2026-12-25T23:03:47Z
-- SHA: 29c8e871be4ab6609e56fea49b0e1ca0599b088f
-- Model: GPT-6
-- The algebraic curvature step for the factor. It remains to construct
-- Strake's isometric splitting and establish the pullback identity below
-- for the differential of a totally geodesic factor inclusion.
open OMA.S_mo_107074

set_option maxHeartbeats 1500000 in
theorem OMA.partial_1 {n d : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (h : NonnegComplexSecAt g x) (J : Fin n → Fin d → ℝ)
    (pull : ∀ a b c e, riem04 f y a b c e =
      ∑ i, ∑ j, ∑ k, ∑ l, riem04 g x i j k l * J i a * J j b * J k c * J l e) :
    NonnegComplexSecAt f y := by
  intro X Y
  let L := fun (V : Fin d → ℂ) (i : Fin n) => ∑ a, (J i a : ℂ) * V a
  apply le_trans (h (L X) (L Y))
  apply le_of_eq
  congr 1
  simp only [L, pull, Complex.ofReal_sum, Complex.ofReal_mul, map_sum, map_mul,
    Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v0 _ => ?_
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v1 _ => ?_
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v2 _ => ?_
  conv_lhs => arg 2; ext; arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v3 _ => ?_
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem OMA.partial_2 {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : NonnegComplexSecAt g x)
    (X Y : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, riem04 g x i j k l * X i * Y j * Y k * X l := by
  have H := h (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re] at H
  exact H

#print axioms OMA.partial_2
#print axioms OMA.partial_1
