import OMAStatements.S_mo_138162
import Mathlib
-- ID: mo-138162
-- UTC: 2026-12-22T14:07:03Z
-- SHA: 28bc0a885bf481418c8de2252a57c93b5f53ac35
-- Model: GPT-6

open Matrix
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_138162.main := by
  classical
  intro n m A₀ P A _ h
  obtain ⟨z, hz⟩ := h
  let C : Matrix (Fin n × Fin n) (Fin m) ℝ := fun p i => A i p.1 p.2
  let b := fun p : Fin n × Fin n => (P - A₀) p.1 p.2
  have hb : b ∈ C.mulVecLin.range := by
    refine ⟨z, ?_⟩
    change C *ᵥ z = b
    funext p
    have e : P - A₀ = ∑ i, z i • A i := by rw [← hz, add_sub_cancel_left]
    unfold b
    rw [e, Matrix.sum_apply]
    simp [Matrix.mulVec, dotProduct, C, mul_comm]
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℝ C.col
  let S := (Set.range a).toFinset
  let B : Matrix (Fin n × Fin n) S ℝ := fun p i => A i p.1 p.2
  have he : ∃ e : κ ≃ S, ∀ k, (e k).val = a k := by
    let f : κ → S := fun k => ⟨a k, by simp [S]⟩
    have hf : Function.Bijective f := by
      constructor
      · exact fun i j h => ha (congrArg Subtype.val h)
      · intro i
        obtain ⟨k, hk⟩ := Set.mem_toFinset.mp i.property
        exact ⟨k, Subtype.ext hk⟩
    exact ⟨Equiv.ofBijective f hf, fun k => rfl⟩
  obtain ⟨e, he⟩ := he
  have ec : C.col ∘ a = B.col ∘ e := by
    funext k p
    change A (a k) p.1 p.2 = A (e k).val p.1 p.2
    rw [he]
  rw [ec, e.surjective.range_comp] at hs
  rw [ec] at hi
  have li : LinearIndependent ℝ B.col := by
    simpa [Function.comp_def] using hi.comp e.symm e.symm.injective
  rw [Matrix.range_mulVecLin, ← hs, ← Matrix.range_mulVecLin] at hb
  obtain ⟨y, hy⟩ := hb
  change B *ᵥ y = b at hy
  have hu : IsUnit (Bᵀ * B).det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      ← coe_mulVecLin, ← LinearMap.ker_eq_bot,
      ← conjTranspose_eq_transpose_of_trivial B, ker_mulVecLin_conjTranspose_mul_self,
      LinearMap.ker_eq_bot, coe_mulVecLin, mulVec_injective_iff]
    exact li
  let x := fun i => if h : i ∈ S then y ⟨i,h⟩ else 0
  have hx (i : S) : x i = y i := by simp [x, i.property]
  refine ⟨S, x, hu, ?_, fun i h => by simp [x,h], ?_⟩
  · intro i
    change x i = (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ b) i
    rw [← hy, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, one_mulVec, hx]
  · have eq : ∑ i, x i • A i = P - A₀ := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (f := fun i => x i • A i)
        (fun i _ h => by simp [x,h]), ← Finset.sum_attach]
      ext i j
      have hh := congrFun hy (i,j)
      rw [Matrix.sum_apply, Finset.attach_eq_univ]
      refine Eq.trans (Finset.sum_congr rfl ?_) hh
      intro k _
      rw [Matrix.smul_apply, hx, smul_eq_mul, mul_comm]
    rw [eq, add_sub_cancel]
