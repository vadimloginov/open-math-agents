import OMAStatements.S_mo_423396
import Mathlib

-- Problem: mo-423396
-- Upstream: https://mathoverflow.net/questions/423396
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_423396
open Finset Matrix

lemma regroup {l n : ℕ} (F : (Fin l → Fin n) → ℝ)
    (hz : ∀ f, ¬ Function.Injective f → F f = 0) :
    ∑ f, F f = ∑ K : Fin l ↪o Fin n, ∑ p : Equiv.Perm (Fin l), F (K ∘ p) := by
  classical
  let g : (Fin l ↪o Fin n) × Equiv.Perm (Fin l) → Fin l → Fin n :=
    fun x => x.1 ∘ x.2
  have hg : Function.Injective g := by
    rintro ⟨K,p⟩ ⟨L,q⟩ (h : K ∘ p = L ∘ q)
    have a : (K ∘ p) ∘ p.symm = K := by ext; simp
    have b : (K ∘ p) ∘ q.symm = L := by rw [h]; ext; simp
    have e := Tuple.unique_monotone (f := K ∘ p) (σ := p.symm) (τ := q.symm)
      (a.symm ▸ K.monotone) (b.symm ▸ L.monotone)
    rw [a,b] at e
    have : K = L := by ext i : 1; exact congrFun e i
    subst L
    have : p = q := by ext i : 1; exact K.injective (congrFun h i)
    subst q
    rfl
  calc
    _ = ∑ f ∈ univ.image g, F f := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro f _ hf
      apply hz
      intro hi
      have hs := (Tuple.monotone_sort f).strictMono_of_injective
        (hi.comp (Tuple.sort f).injective)
      apply hf
      refine mem_image.mpr ⟨(⟨⟨_, hs.injective⟩, hs.le_iff_le⟩, (Tuple.sort f).symm), mem_univ _, ?_⟩
      funext i
      change f (Tuple.sort f ((Tuple.sort f).symm i)) = f i
      simp
    _ = _ := by rw [sum_image hg.injOn, Fintype.sum_prod_type]

lemma formula {k n m l : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (I : Fin l ↪o Fin k) (J : Fin l ↪o Fin m) :
    ((A * B).submatrix I J).det =
      ∑ K : Fin l ↪o Fin n, (A.submatrix I K).det * (B.submatrix K J).det := by
  classical
  let F := fun f : Fin l → Fin n =>
    (A.submatrix I f).det * ∏ j, B (f j) (J j)
  have hz : ∀ f, ¬ Function.Injective f → F f = 0 := by
    intro f hf
    obtain ⟨i,j,h,ne⟩ := Function.not_injective_iff.mp hf
    have z : (A.submatrix I f).det = 0 :=
      det_zero_of_column_eq ne (by intro r; simp [h])
    simp [F,z]
  calc
    _ = ∑ f, F f := by
      simp only [F, det_apply', submatrix_apply, mul_apply, prod_univ_sum,
        Fintype.piFinset_univ, mul_sum, sum_mul, prod_mul_distrib, mul_assoc]
      rw [sum_comm]
    _ = _ := by
      rw [regroup F hz]
      refine sum_congr rfl fun K _ => ?_
      rw [det_apply' (B.submatrix K J), mul_sum]
      refine sum_congr rfl fun p _ => ?_
      have e : (A.submatrix I (K ∘ p)).det =
          (Equiv.Perm.sign p : ℤ) * (A.submatrix I K).det :=
        det_permute' p (A.submatrix I K)
      simp only [F, e, submatrix_apply, Function.comp_apply]
      ring

end OMA.Aux_mo_423396

theorem OMA.solution : type_of% @OMA.S_mo_423396.main := by
  refine ⟨@OMA.Aux_mo_423396.formula, ?_⟩
  intro k n m A B ha hb l I J
  rw [OMA.Aux_mo_423396.formula]
  exact Finset.sum_nonneg fun K _ => mul_nonneg (ha l I K) (hb l K J)
