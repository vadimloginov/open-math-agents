import OMAStatements.S_mo_375041
import Mathlib
-- ID: mo-375041
-- UTC: 2026-12-25T23:28:31Z
-- SHA: 6d01481b986517af9205a1d1067d4dc49c4ebea9
-- Model: GPT-6
-- The rows give commutative right coideal subalgebras generating K.
-- It remains to construct a nilpotent fusion category with equivalent braided center.

open OMA.S_mo_375041
open scoped TensorProduct

theorem OMA.partial_1 (K : Type) [HopfCStarAlgebra K] [FiniteDimensional ℂ K]
    (h : IsQuantumPermGroup K) :
    ∃ (n : ℕ) (A : Fin n → Subalgebra ℂ K), (⨆ i, A i) = ⊤ ∧
      ∀ i, IsMulCommutative (A i) ∧ ∀ x ∈ A i,
        Coalgebra.comul (R := ℂ) x ∈ Submodule.span ℂ
          {z : K ⊗[ℂ] K | ∃ a ∈ A i, ∃ b : K, z = a ⊗ₜ[ℂ] b} := by
  obtain ⟨n, _, u, _, hr, _, _, _, hd, _, _, hg⟩ := h
  let A := fun i => Algebra.adjoin ℂ (Set.range (u i))
  refine ⟨n, A, ?_, fun i => ⟨?_, ?_⟩⟩
  · apply top_unique
    rw [← hg]
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact (le_iSup A i) (Algebra.subset_adjoin (Set.mem_range_self j))
  · apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩
    by_cases e : j = k
    · rw [e]
    rw [hr i j k e, hr i k j (Ne.symm e)]
  · let S := {z : K ⊗[ℂ] K | ∃ a ∈ A i, ∃ b : K, z = a ⊗ₜ[ℂ] b}
    intro x hx
    change x ∈ Algebra.adjoin ℂ (Set.range (u i)) at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      rw [hd]
      exact Submodule.sum_mem _ fun k _ => Submodule.subset_span
        ⟨u i k, Algebra.subset_adjoin (Set.mem_range_self k), u k j, rfl⟩
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, one_mem _, 1, rfl⟩)
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mul a b _ _ ha hb =>
      rw [Bialgebra.comul_mul]
      have hc : Submodule.span ℂ S * Submodule.span ℂ S ≤ Submodule.span ℂ S := by
        rw [Submodule.span_mul_span]
        apply Submodule.span_mono
        rintro _ ⟨_, ⟨a, ha, b, rfl⟩, _, ⟨c, hc, d, rfl⟩, rfl⟩
        exact ⟨a*c, mul_mem ha hc, b*d, Algebra.TensorProduct.tmul_mul_tmul ..⟩
      exact hc (Submodule.mul_mem_mul ha hb)
