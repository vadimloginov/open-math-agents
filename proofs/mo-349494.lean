import OMAStatements.S_mo_349494
import Mathlib

-- Problem: mo-349494
-- Upstream: https://mathoverflow.net/questions/349494
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_349494
open scoped Classical

namespace OMA.Aux_mo_349494

variable {R C : Type} [CommRing R] [Fintype C] [PartialOrder C]

lemma boundary_apply (K : CellularIncidence C) (M : C → ModuleCat R)
    (T : ∀ s t, M s →ₗ[R] M t) (n : ℕ)
    (x : ∀ s : Cells K.dim (n + 1), M s.val) (t : Cells K.dim n) :
    cellularBoundary K M T n x t =
      ∑ s : Cells K.dim (n + 1), K.sign n s t • T s.val t.val (x s) := by
  simp only [cellularBoundary, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

lemma cycles (f : ℤ → R) :
    (∀ i, lineBoundary f i = 0) ↔ ∃ a : R, ∀ i, f i = a := by
  simp only [lineBoundary, sub_eq_zero]
  constructor
  · intro h
    refine ⟨f 0, fun i => ?_⟩
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (h (↑i + 1)).symm.trans (by simpa using ih)
    | pred i ih => exact (h (-↑i)).trans ih
  · rintro ⟨a, ha⟩ i
    rw [ha, ha]

end OMA.Aux_mo_349494

open OMA.Aux_mo_349494

theorem OMA.solution : type_of% @OMA.S_mo_349494.main := by
  intro R C _ _ _ _ K L
  refine ⟨?_, ?_, cycles, ?_⟩
  · intro n
    apply LinearMap.ext
    intro x
    funext t
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
      sectionBoundary, boundary_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    calc
      _ = ∑ u : Cells K.dim (n + 1), (K.sign n u t * K.sign (n + 1) s u) •
          sectionTransfer L s.val t.val (x s) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : t.val ≤ u.val
        · by_cases k : u.val ≤ s.val
          · simp only [sectionTransfer, dif_pos h, dif_pos k, dif_pos (h.trans k),
              ← L.restriction_trans h k]
            rfl
          · simp [K.nonface _ _ _ k]
        · simp [K.nonface _ _ _ h]
      _ = 0 := by rw [← Finset.sum_smul, K.cancellation, zero_smul]
  · intro P p n
    apply LinearMap.ext
    intro x
    funext t
    change P.eval t.val (p t.val) (sectionBoundary K L n x t) =
      pointBoundary K P p n (stratumEval K P p (n + 1) x) t
    simp only [sectionBoundary, pointBoundary, boundary_apply, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : t.val ≤ s.val
    · simp [sectionTransfer, pointTransfer, h, closedEval, L.restriction_refl, stratumEval]
    · simp [sectionTransfer, pointTransfer, h]
  · intro f hf h
    obtain ⟨a, ha⟩ := (cycles f).mp h
    obtain ⟨i, hi⟩ := hf.exists_notMem
    funext j
    exact (ha j).trans ((ha i).symm.trans (Function.notMem_support.mp hi))
