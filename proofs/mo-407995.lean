import OMAStatements.S_mo_407995
import Mathlib

-- Problem: mo-407995
-- Upstream: https://mathoverflow.net/questions/407995
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped TensorProduct
open OMA.S_mo_407995

theorem OMA.solution : type_of% @OMA.S_mo_407995.main := by
  intro ι V _ _ _ b
  let s := TensorProduct.comm (ZMod 2) V V
  let B := b.tensorProduct b
  let P := B.constr (ZMod 2) (fun ij => if ij.1 < ij.2 then B ij else 0)
  have hp (i j : ι) : P (b i ⊗ₜ[ZMod 2] b j) =
      if i < j then b i ⊗ₜ[ZMod 2] b j else 0 := by
    unfold P B
    rw [← Module.Basis.tensorProduct_apply, Module.Basis.constr_basis]
  have hs (i j : ι) : s (b i ⊗ₜ[ZMod 2] b j) = b j ⊗ₜ[ZMod 2] b i := by
    simp [s]
  have off (i j : ι) (h : i ≠ j) : b i ⊗ₜ[ZMod 2] b j ∈ offDiagSubmodule b :=
    Submodule.subset_span ⟨i, j, h, rfl⟩
  have hd : ∀ x ∈ diagSubmodule b, s x = x ∧ P x = 0 := by
    intro x hx
    unfold diagSubmodule at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      simp only [hs, hp, lt_self_iff_false, if_false, and_self]
    | zero => simp
    | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
    | smul a x _ hx => simp [hx.1, hx.2]
  have hf : ∀ x ∈ offDiagSubmodule b, P x + s (P (s x)) = x ∧
      P x + s (P x) ∈ symOffDiagSubmodule b := by
    intro x hx
    unfold offDiagSubmodule at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, j, hij, rfl⟩ := h
      rcases lt_or_gt_of_ne hij with h | h
      · simp only [hs, hp, if_pos h, if_neg (not_lt.mpr h.le), map_zero, add_zero,
          true_and]
        exact Submodule.subset_span ⟨i, j, h, rfl⟩
      · simp [hs, hp, h, not_lt.mpr h.le]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add]
      constructor
      · rw [add_add_add_comm, hx.1, hy.1]
      · rw [add_add_add_comm]
        exact Submodule.add_mem _ hx.2 hy.2
    | smul a x _ hx =>
      simp only [map_smul, ← smul_add, hx.1, true_and]
      exact Submodule.smul_mem _ a hx.2
  refine ⟨⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩,
    fun x hx => (hd x hx).1, ?_⟩
  · intro x hx hy
    exact (hf x hy).1.symm.trans (by simp [(hd x hx).1, (hd x hx).2])
  · apply top_unique
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [show B (i, j) = _ from Module.Basis.tensorProduct_apply b b i j]
    by_cases h : i = j
    · subst j
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.mem_sup_right (off i j h)
  · ext x
    change (x ∈ offDiagSubmodule b ∧ s x = x) ↔ x ∈ symOffDiagSubmodule b
    constructor
    · rintro ⟨hx, he⟩
      obtain ⟨h, hm⟩ := hf x hx
      rw [he] at h
      exact h ▸ hm
    · intro hx
      unfold symOffDiagSubmodule at hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨i, j, hij, rfl⟩ := h
        exact ⟨Submodule.add_mem _ (off i j hij.ne) (off j i hij.ne'),
          by rw [map_add, hs, hs, add_comm]⟩
      | zero => simp
      | add x y _ _ hx hy =>
        exact ⟨Submodule.add_mem _ hx.1 hy.1, by rw [map_add, hx.2, hy.2]⟩
      | smul a x _ hx =>
        exact ⟨Submodule.smul_mem _ a hx.1, by rw [map_smul, hx.2]⟩
