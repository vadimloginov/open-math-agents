import OMAStatements.S_mo_431130
import Mathlib

-- ID: mo-431130
-- UTC: 2026-12-26T12:25:25Z
-- Source: 6591552e8e40240e4e89ab56761e171e784606e6
-- Model: GPT-6
-- The two extreme pieces cannot share a hinge, even at the final time.
-- This excludes complete hinge graphs. Longer chains remain possible,
-- and the argument does not decide the circle-squaring question.
open Set Metric OMA.S_mo_431130

theorem OMA.partial_1 {n : ℕ}
    (P : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (f : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (ha : (⋃ i, P i) = closedBall 0 1)
    (hi : ∀ i, Isometry (f i))
    (hb : (⋃ i, f i '' P i) = closedBall (-e₀) 1 ∪ closedBall e₀ 1) :
    ∃ i j, i ≠ j ∧ ∀ h ∈ closedBall 0 1, f i h ≠ f j h := by
  have he : ‖e₀‖ = 1 := by simp [e₀]
  let z := e₀ + e₀
  have hz : z ∈ closedBall e₀ 1 := by simp [mem_closedBall, dist_eq_norm, z, he]
  have hn : -z ∈ closedBall (-e₀) 1 := by simpa [mem_closedBall] using hz
  have h4 : dist z (-z) = 4 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ z, norm_smul]
    unfold z
    rw [← two_smul ℝ e₀, norm_smul, he]
    norm_num
  have hp : z ∈ ⋃ i, f i '' P i := by rw [hb]; exact Or.inr hz
  have hm : -z ∈ ⋃ i, f i '' P i := by rw [hb]; exact Or.inl hn
  obtain ⟨i, x, hx, ex⟩ := mem_iUnion.mp hp
  obtain ⟨j, y, hy, ey⟩ := mem_iUnion.mp hm
  have bound (k) (v) (hv : v ∈ P k) : ‖v‖ ≤ 1 := by
    have H := mem_iUnion.mpr ⟨k, hv⟩
    rw [ha, mem_closedBall, dist_zero_right] at H
    exact H
  have bx := bound i x hx
  have by' := bound j y hy
  rw [← ey, ← ex] at h4
  have hij : i ≠ j := by
    rintro rfl
    rw [(hi i).dist_eq, dist_eq_norm] at h4
    linarith [norm_sub_le x y]
  refine ⟨i, j, hij, ?_⟩
  intro h hh eq
  rw [mem_closedBall, dist_zero_right] at hh
  have ht := dist_triangle (f i x) (f i h) (f j y)
  rw [h4, (hi i).dist_eq, eq, (hi j).dist_eq, dist_comm h y,
    dist_eq_norm, dist_eq_norm] at ht
  have opp (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ ≤ 1) (hs : 2 ≤ ‖v - h‖) :
      v = -h := by
    apply eq_neg_of_add_eq_zero_left
    apply norm_eq_zero.mp
    nlinarith [parallelogram_law_with_norm ℝ v h, norm_nonneg v, norm_nonneg h,
      norm_nonneg (v + h)]
  have xy : x = y := (opp x bx (by linarith [norm_sub_le y h])).trans
    (opp y by' (by linarith [norm_sub_le x h])).symm
  exact Set.disjoint_left.mp (hd hij) hx (xy.symm ▸ hy)
