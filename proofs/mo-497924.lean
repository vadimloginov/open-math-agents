import OMAStatements.S_mo_497924
import Mathlib

-- Problem: mo-497924
-- Upstream: https://mathoverflow.net/questions/497924
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_497924 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_497924.main := by
  classical
  intro R _ e d K hK
  have fg : (grassIdeal R e d K).FG := by
    obtain ⟨s, hs⟩ := hK
    let t := (s ×ˢ (Finset.univ : Finset (Fin e))).image
      (fun p => evalRel p.1 p.2)
    refine ⟨t, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
    · intro p hp
      obtain ⟨⟨w,i⟩, hw, rfl⟩ := Finset.mem_image.mp hp
      apply Ideal.subset_span
      exact ⟨w, hs ▸ Submodule.subset_span (Finset.mem_product.mp hw).1, i, rfl⟩
    · rintro p ⟨w, hw, i, rfl⟩
      rw [← hs] at hw
      change evalRel w i ∈ Ideal.span (t : Set (MvPolynomial (Fin e × Fin d) R))
      induction hw using Submodule.span_induction with
      | mem w hw =>
        apply Ideal.subset_span
        exact Finset.mem_image.mpr ⟨(w,i), Finset.mem_product.mpr ⟨hw, Finset.mem_univ _⟩, rfl⟩
      | zero => simp [evalRel]
      | add x y _ _ hx hy =>
        convert add_mem hx hy using 1
        simp only [evalRel, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
        ring
      | smul a x _ hx =>
        convert Ideal.mul_mem_left _ (C a) hx using 1
        simp only [evalRel, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intros
        ring
  refine ⟨fg, Algebra.FinitePresentation.quotient fg, ?_⟩
  intro B _ _ φ
  have hC (a : R) : φ (C a) = algebraMap R B a := φ.commutes a
  rw [grassIdeal, Ideal.span_le]
  constructor
  · intro h w hw i
    have hz : φ (evalRel w i) = 0 := h ⟨w, hw, i, rfl⟩
    simpa only [evalRel, map_add, map_sum, map_mul, hC] using hz
  · rintro h p ⟨w, hw, i, rfl⟩
    change φ (evalRel w i) = 0
    simpa only [evalRel, map_add, map_sum, map_mul, hC] using h w hw i
