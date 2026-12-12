import OMAStatements.S_mo_311079
import Mathlib

-- Problem: mo-311079
-- Upstream: https://mathoverflow.net/questions/311079
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_311079
open Matrix
variable {K : Type} [Field K] {m n : ℕ}

def amp (K : Type) [Field K] (m k : ℕ) :
    Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m × Fin k) (Fin m × Fin k) K where
  toFun A := Matrix.of fun p q => if p.2 = q.2 then A p.1 q.1 else 0
  map_zero' := by ext; simp
  map_add' A B := by ext; simp; split <;> simp
  map_one' := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  map_mul' A B := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [mul_apply, Fintype.sum_prod_type, ite_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all

lemma divides (ψ : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin n) (Fin n) K)
    (o : Fin m) : m ∣ n := by
  let E := fun i j : Fin m => ψ (single i j 1)
  have prod (i j k : Fin m) : E i j * E j k = E i k := by
    simp [E, ← map_mul, single_mul_single_same]
  let W := LinearMap.range (E o o).mulVecLin
  have fixW (w : W) : E o o *ᵥ w.val = w.val := by
    obtain ⟨v,hv⟩ := w.property
    rw [← hv, mulVecLin_apply, mulVec_mulVec, prod]
  let e : (Fin n → K) ≃ₗ[K] (Fin m → W) :=
    { toFun := fun v i => ⟨E o i *ᵥ v, E o i *ᵥ v, by
        rw [mulVecLin_apply, mulVec_mulVec, prod]⟩
      invFun := fun w => ∑ i, E i o *ᵥ (w i).val
      map_add' := by intro x y; funext i; apply Subtype.ext; exact mulVec_add (E o i) x y
      map_smul' := by intro c x; funext i; apply Subtype.ext; exact mulVec_smul (E o i) c x
      left_inv := by
        intro v
        change ∑ i, E i o *ᵥ E o i *ᵥ v = v
        simp_rw [mulVec_mulVec, prod]
        rw [← sum_mulVec]
        simp [E, ← map_sum, sum_single_one]
      right_inv := by
        intro w
        funext i
        apply Subtype.ext
        change E o i *ᵥ (∑ j, E j o *ᵥ (w j).val) = (w i).val
        rw [mulVec_sum, Finset.sum_eq_single i]
        · rw [mulVec_mulVec, prod, fixW]
        · intro j _ hj
          rw [mulVec_mulVec]
          simp [E, ← map_mul, single_mul_single_of_ne _ _ _ _ (Ne.symm hj)]
        · simp }
  exact ⟨Module.finrank K W, by
    simpa [Module.finrank_pi_fintype] using e.finrank_eq⟩

end OMA.Aux_mo_311079
open Matrix OMA.Aux_mo_311079

theorem OMA.solution : type_of% @OMA.S_mo_311079.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ m
    have masa (A : Matrix (Fin m) (Fin m) K) :
        (∀ f : Fin m → K, A * diagonal f = diagonal f * A) ↔
        ∃ g : Fin m → K, A = diagonal g := by
      constructor
      · intro h
        refine ⟨fun i => A i i, ?_⟩
        ext i j
        by_cases hij : i = j
        · subst j; simp
        · simpa [mul_diagonal, diagonal_mul, hij, diagonal_apply] using
            congrArg (fun M => M i j) (h (fun t => if t = j then 1 else 0))
      · rintro ⟨g,rfl⟩ f
        simp [diagonal_mul_diagonal, mul_comm]
    refine ⟨diagonal_injective, masa, ?_, ?_⟩
    · intro hm
      let i : Fin m := ⟨0, by omega⟩
      let j : Fin m := ⟨1, by omega⟩
      have h : j ≠ i := by simp [i,j]
      refine ⟨single i i 1, single i j 1, ?_⟩
      rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ h]
      intro he
      simpa using congrArg (fun M => M i j) he
    · intro hm A
      constructor
      · intro h
        obtain ⟨g,rfl⟩ := (masa A).mp fun f => h _
        let o : Fin m := ⟨0,hm⟩
        have hg (i : Fin m) : g i = g o := by
          simpa [mul_diagonal, diagonal_mul] using
            congrArg (fun M => M i o) (h (single i o 1))
        exact ⟨g o, by rw [smul_one_eq_diagonal]; exact congrArg diagonal (funext hg)⟩
      · rintro ⟨c,rfl⟩ B
        simp
  · intro K _ _ m k hk
    let o : Fin k := ⟨0,hk⟩
    let ι : (Fin m → K) →ₐ[K] (Fin m × Fin k → K) :=
      { toFun := fun f p => f p.1
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    refine ⟨ι, amp K m k, ?_, ?_, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro f g h
      exact funext fun i => congrFun h (i,o)
    · intro A B h
      ext i j
      simpa [amp] using congrArg (fun M => M (i,o) (j,o)) h
    · intro f
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [amp, ι, diagonal_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
      rfl
    · intro A
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [amp, eq_comm]
      split <;> simp
  · intro K _ _ m hm
    dsimp only
    have hm' : (m : K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    refine ⟨fun A B => by rw [trace_mul_comm], by simp [hm'], fun f => by simp, ?_, ?_⟩
    · intro k hk A
      have hk' : (k : K) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      simp [trace, diag, Fintype.sum_prod_type, ← Finset.mul_sum]
      field_simp
    · intro φ h h1 A
      let o : Fin m := ⟨0,hm⟩
      have hd (i : Fin m) : φ (single i i 1) = φ (single o o 1) := by
        simpa [single_mul_single_same] using h (single i o 1) (single o i 1)
      have norm : φ (single o o 1) = (m : K)⁻¹ := by
        rw [← sum_single_one, map_sum] at h1
        simp_rw [hd] at h1
        simp at h1
        exact (eq_inv_of_mul_eq_one_right h1)
      have he (i j : Fin m) (x : K) :
          φ (single i j x) = if i = j then (m : K)⁻¹ * x else 0 := by
        split
        · subst j
          have hx : single i i x = x • single i i (1 : K) := by simp [smul_single]
          rw [hx, map_smul, hd, norm, smul_eq_mul, mul_comm]
        · next hij =>
            simpa [single_mul_single_same, single_mul_single_of_ne _ _ _ _ (Ne.symm hij)]
              using h (single i i 1) (single i j x)
      conv_lhs => rw [matrix_eq_sum_single A]
      simp [map_sum, he, trace, diag, Finset.mul_sum]
  · intro K _ m n hm hn
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    refine ⟨fun ψ => ψ.toRingHom.injective, ?_⟩
    constructor
    · rintro ⟨ψ⟩
      exact divides ψ ⟨0,hm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨(reindexAlgEquiv K K finProdFinEquiv).toAlgHom.comp (amp K m k)⟩
