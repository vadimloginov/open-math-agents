import OMAStatements.S_mo_148656
import Mathlib

-- Problem: mo-148656
-- Upstream: https://mathoverflow.net/questions/148656
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_148656

open OMA.S_mo_148656 Matrix

def swapA (K : Type) [Field K] : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

theorem swapA_mul (K : Type) [Field K] : swapA K * (swapA K)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapA, Matrix.mul_apply, Fin.sum_univ_three]

theorem swapA_t (K : Type) [Field K] : (swapA K)ᵀ = swapA K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapA]

def gmat (K : Type) [Field K] : Matrix Index Index K := fromBlocks (swapA K) 0 0 (swapA K)

theorem gmat_mem (K : Type) [Field K] : gmat K ∈ symplecticGroup (Fin 3) K := by
  rw [SymplecticGroup.mem_iff]
  simp only [gmat, Matrix.J, fromBlocks_transpose, fromBlocks_multiply, swapA_t]
  have h := swapA_mul K
  rw [swapA_t] at h
  simp [h]

theorem cong_g (K : Type) [Field K] :
    cong ⟨gmat K, gmat_mem K⟩ (highest K) = -highest K := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [cong, gmat, highest, swapA, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Matrix.single, fromBlocks]

end OMA.Aux_mo_148656

open OMA.Aux_mo_148656 in
theorem OMA.solution : type_of% @OMA.S_mo_148656.main := by
  intro K _ _ _
  have h3 : ((3 : ℕ) : K) = 0 := CharP.cast_eq_zero K 3
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K 3] at this
    norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · intro d d' h
    have e1 := congrFun (congrFun (congrFun h
      (Matrix.single (Sum.inl 0) (Sum.inl 1) 1)) (Sum.inl 0)) (Sum.inl 1)
    have e2 := congrFun (congrFun (congrFun h
      (Matrix.single (Sum.inl 0) (Sum.inl 1) 1)) (Sum.inl 1)) (Sum.inl 0)
    have e3 := congrFun (congrFun (congrFun h
      (Matrix.single (Sum.inl 0) (Sum.inr 0) 1)) (Sum.inl 1)) (Sum.inr 1)
    simp [OMA.S_mo_148656.brauerAction, OMA.S_mo_148656.form, Matrix.J, Matrix.single,
      Fintype.sum_sum_type, Fin.sum_univ_three] at e1 e2 e3
    funext i
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
  · refine ⟨LinearMap.id, ?_, ?_⟩
    · intro h
      have := congrArg (fun f : K →ₗ[K] K => f 1) h
      simp at this
    · intro d x
      have h6 : (6 : K) = 0 := by
        have : (6 : K) = 2 * ((3 : ℕ) : K) := by norm_num
        rw [this, h3, mul_zero]
      simp [OMA.S_mo_148656.columnCell, OMA.S_mo_148656.emptyCell, h6]
  · intro f hf
    have hmem : ∀ g : Matrix.symplecticGroup (Fin 3) K,
        OMA.S_mo_148656.cong g (OMA.S_mo_148656.highest K) ∈ OMA.S_mo_148656.weyl K :=
      fun g => Submodule.subset_span ⟨g, rfl⟩
    have hh : OMA.S_mo_148656.highest K ∈ OMA.S_mo_148656.weyl K := by
      have := hmem 1
      simpa [OMA.S_mo_148656.cong] using this
    have hval : ∀ g : Matrix.symplecticGroup (Fin 3) K,
        f ⟨_, hmem g⟩ = f ⟨_, hh⟩ := fun g => hf g ⟨_, hh⟩ ⟨_, hmem g⟩ rfl
    have hz : f ⟨_, hh⟩ = 0 := by
      have e := hval ⟨gmat K, gmat_mem K⟩
      have : (⟨_, hmem ⟨gmat K, gmat_mem K⟩⟩ : OMA.S_mo_148656.weyl K) = -⟨_, hh⟩ := by
        ext1; simp [cong_g]
      rw [this, map_neg] at e
      have : (2 : K) * f ⟨_, hh⟩ = 0 := by linear_combination -e
      exact (mul_eq_zero.mp this).resolve_left h2
    ext ⟨x, hx⟩
    simp only [LinearMap.zero_apply]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      rw [hval g, hz]
    | zero => exact map_zero f
    | add a b ha hb iha ihb =>
      have : (⟨a + b, Submodule.add_mem _ ha hb⟩ : OMA.S_mo_148656.weyl K) =
        ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [this, map_add, iha, ihb, add_zero]
    | smul c a ha iha =>
      have : (⟨c • a, Submodule.smul_mem _ c ha⟩ : OMA.S_mo_148656.weyl K) =
        c • ⟨a, ha⟩ := rfl
      rw [this, map_smul, iha, smul_zero]
