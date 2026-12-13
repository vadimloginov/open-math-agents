import OMAStatements.S_mo_229719
import Mathlib

-- Problem: mo-229719
-- Upstream: https://mathoverflow.net/questions/229719
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_229719

theorem OMA.solution : type_of% @OMA.S_mo_229719.main := by
  intro n A V _ _ _ _ _ _ e ε d hs ha hl hc
  have sq (v : V) : cliffordDirac e d (cliffordDirac e d v) =
      ∑ k, ε k • d k (d k v) := by
    let F (i j : Fin n) := (e i * e j) • d i (d j v)
    have expand : cliffordDirac e d (cliffordDirac e d v) = ∑ i, ∑ j, F i j := by
      simp only [cliffordDirac, map_sum, hl, Finset.smul_sum, F, mul_smul]
    rw [expand]
    apply smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0)
    simp only [two_smul]
    calc
      _ = ∑ i, ∑ j, (F i j + F j i) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => F j i)]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [F, hs, smul_assoc, one_smul]
        · intro j _ h
          unfold F
          rw [hc j i v, ← add_smul, ha i j h.symm, zero_smul]
        · simp
  refine ⟨sq, ?_⟩
  intro he t ht hd v
  have comm : t (cliffordDirac e d v) = cliffordDirac e d (t v) := by
    simp only [cliffordDirac, map_sum, ht, hd]
  have subD (x y : V) : cliffordDirac e d (x - y) =
      cliffordDirac e d x - cliffordDirac e d y := by
    simp only [cliffordDirac, map_sub, smul_sub, Finset.sum_sub_distrib]
  have addD (x y : V) : cliffordDirac e d (x + y) =
      cliffordDirac e d x + cliffordDirac e d y := by
    simp only [cliffordDirac, map_add, smul_add, Finset.sum_add_distrib]
  constructor <;>
    simp only [map_sub, map_add, comm, subD, addD, sq, he, neg_one_smul,
      Finset.sum_neg_distrib] <;> abel
