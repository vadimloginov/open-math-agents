import OMAStatements.S_mo_124552
import Mathlib

-- Problem: mo-124552
-- Upstream: https://mathoverflow.net/questions/124552
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux124552
open OMA.S_mo_124552

theorem frob_svd {m n r : ℕ} (S : Finset (Fin r)) (σ : Fin r → ℝ)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (hu : ∀ a b : Fin r, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (hv : ∀ a b : Fin r, dotProduct (v a) (v b) = if a = b then 1 else 0) :
    frobSq (svdSum S σ u v) = ∑ s ∈ S, (σ s) ^ 2 := by
  have entry : ∀ i j, svdSum S σ u v i j = ∑ s ∈ S, σ s * (u s i * v s j) := by
    intro i j; simp [svdSum, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have step : frobSq (svdSum S σ u v) =
      ∑ i : Fin m, ∑ j : Fin n, ∑ s ∈ S, ∑ t ∈ S,
        σ s * σ t * (u s i * u t i) * (v s j * v t j) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [entry, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have swap : (∑ i : Fin m, ∑ j : Fin n, ∑ s ∈ S, ∑ t ∈ S,
        σ s * σ t * (u s i * u t i) * (v s j * v t j)) =
      ∑ s ∈ S, ∑ t ∈ S, ∑ i : Fin m, ∑ j : Fin n,
        σ s * σ t * (u s i * u t i) * (v s j * v t j) := by
    calc _ = ∑ i : Fin m, ∑ s ∈ S, ∑ t ∈ S, ∑ j : Fin n,
          σ s * σ t * (u s i * u t i) * (v s j * v t j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
  have inner : ∀ s t, (∑ i : Fin m, ∑ j : Fin n,
        σ s * σ t * (u s i * u t i) * (v s j * v t j)) =
      σ s * σ t * dotProduct (u s) (u t) * dotProduct (v s) (v t) := by
    intro s t
    rw [show σ s * σ t * dotProduct (u s) (u t) * dotProduct (v s) (v t) =
      (σ s * σ t) * (dotProduct (u s) (u t) * dotProduct (v s) (v t)) by ring,
      dotProduct, dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [step, swap]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [inner, hu, hv]
  rw [Finset.sum_eq_single s]
  · simp; ring
  · intro t _ hts; simp [Ne.symm hts]
  · intro h; exact absurd hs h

end OMA.Aux124552

open OMA.Aux124552 OMA.S_mo_124552 in
theorem OMA.solution : type_of% @OMA.S_mo_124552.main := by
  intro m n r σ u v hu hv k
  have hsplit : svdSum Finset.univ σ u v -
      svdSum (Finset.univ.filter (fun s : Fin r => s.val < k)) σ u v =
      svdSum (Finset.univ.filter (fun s : Fin r => k ≤ s.val)) σ u v := by
    unfold svdSum
    rw [sub_eq_iff_eq_add', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin r => s.val < k)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext s; simp
  have hsum : ∑ s : Fin r, (σ s) ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin r => s.val < k), (σ s) ^ 2 +
      ∑ s ∈ Finset.univ.filter (fun s : Fin r => k ≤ s.val), (σ s) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin r => s.val < k)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext s; simp
  simp only
  rw [hsplit, frob_svd _ _ _ _ hu hv, frob_svd _ _ _ _ hu hv, frob_svd _ _ _ _ hu hv]
  exact ⟨rfl, rfl, hsum⟩
