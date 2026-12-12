import OMAStatements.S_mo_12554
import Mathlib

-- Problem: mo-12554
-- Upstream: https://mathoverflow.net/questions/12554
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_12554 Matrix

namespace OMA.Aux_mo_12554

lemma walk {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (s : E × Bool) (rest : List (E × Bool))
    (h : IsOrientedWalk src tgt (s :: rest)) (v : V) :
    (incidenceMat src tgt *ᵥ walkChain (s :: rest)) v =
      (if v = stepHead src tgt (rest.getLastD s) then 1 else 0) -
      (if v = stepTail src tgt s then 1 else 0) := by
  have step (a : E × Bool) (l : List (E × Bool)) :
      (incidenceMat src tgt *ᵥ walkChain (a :: l)) v =
        ((if v = stepHead src tgt a then 1 else 0) -
        (if v = stepTail src tgt a then 1 else 0)) +
        (incidenceMat src tgt *ᵥ walkChain l) v := by
    obtain ⟨e,b⟩ := a
    cases b <;> simp [mulVec, dotProduct, walkChain, mul_add, Finset.sum_add_distrib,
      mul_ite, stepHead, stepTail, incidenceMat]
  induction rest generalizing s with
  | nil => rw [step]; simp [walkChain]
  | cons a l ih =>
    rw [IsOrientedWalk] at h
    rw [step, ih a h.2, h.1]
    simp only [List.getLastD_cons]
    ring

end OMA.Aux_mo_12554

theorem OMA.solution : type_of% @OMA.S_mo_12554.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V E _ _ _ src tgt
    have col (e : E) : (∑ v, incidenceMat src tgt v e) = 0 := by
      simp [incidenceMat, Finset.sum_sub_distrib]
    refine ⟨col, fun x => ?_⟩
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, col]
  · intro V E _ _ _ src tgt s l h v
    exact OMA.Aux_mo_12554.walk src tgt s l h v
  · intro V E F _ _ _ src tgt bdry h
    ext v f
    change (incidenceMat src tgt *ᵥ walkChain (bdry f)) v = 0
    specialize h f
    cases he : bdry f with
    | nil => simp [walkChain]
    | cons s l =>
      rw [he, IsClosedWalk] at h
      rw [OMA.Aux_mo_12554.walk src tgt s l h.1, h.2, sub_self]
  · intro V E _ _ src tgt x
    simp [funext_iff, mulVec, dotProduct, incidenceMat, sub_mul, ite_mul,
      Finset.sum_sub_distrib, sub_eq_zero]
  · intro V E F _ _ _ A B
    have energy (x : E → Int) :
        dotProduct x (laplacian1 A B *ᵥ x) =
        dotProduct (A *ᵥ x) (A *ᵥ x) + dotProduct (Bᵀ *ᵥ x) (Bᵀ *ᵥ x) := by
      rw [laplacian1, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_add, dotProduct_transpose_mulVec, dotProduct_mulVec x B,
        ← mulVec_transpose]
    refine ⟨by simp [laplacian1], energy, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        have eq := energy x
        rw [h, dotProduct_zero] at eq
        have nn {ι : Type} [Fintype ι] (z : ι → Int) : 0 ≤ dotProduct z z :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
        have ha := nn (A *ᵥ x)
        have hb := nn (Bᵀ *ᵥ x)
        rw [← dotProduct_self_eq_zero, ← dotProduct_self_eq_zero]
        omega
      · rintro ⟨ha,hb⟩
        rw [laplacian1, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha, hb]
        simp
    · intro h u y
      rw [dotProduct_comm, dotProduct_transpose_mulVec, mulVec_mulVec, h]
      simp
