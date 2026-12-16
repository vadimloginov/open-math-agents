import OMAStatements.S_mo_366918
import Mathlib

-- Problem: mo-366918
-- Upstream: https://mathoverflow.net/questions/366918
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_366918

namespace OMA.Aux_mo_366918

lemma nonzero (d : ℕ) : staircaseDenominator d ≠ 0 := by
  classical
  let e : Fin d → ℕ := fun j => (Fin.rev j).val
  have uniq (σ τ : Equiv.Perm (Fin d)) :
      pairExponent e σ τ = pairExponent e 1 1 ↔ σ = 1 ∧ τ = 1 := by
    constructor
    · intro h
      constructor
      · refine Equiv.ext fun j => ?_
        apply Fin.rev_injective
        apply Fin.ext
        exact DFunLike.congr_fun h (Sum.inl j)
      · refine Equiv.ext fun j => ?_
        apply Fin.rev_injective
        apply Fin.ext
        exact DFunLike.congr_fun h (Sum.inr j)
    · rintro ⟨rfl, rfl⟩
      rfl
  intro h
  change pairAlternant e = 0 at h
  have hc := congrArg (MvPolynomial.coeff (pairExponent e 1 1)) h
  simp [pairAlternant, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    uniq, ite_and] at hc

lemma eigen {d : ℕ} (k : ℕ) (e : Fin d → ℕ) :
    cutAndJoin k (pairAlternant e) = shiftedWeight k e • pairAlternant e := by
  simp only [pairAlternant, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hw : shiftedWeight k (fun j => pairExponent e σ τ (Sum.inl j)) =
      shiftedWeight k e := by
    unfold shiftedWeight
    rw [← Equiv.sum_comp σ (fun j => ((e j : ℚ) - d + 1 / 2) ^ k)]
    rfl
  have mono (u : Exponents d) (c : ℚ) :
      cutAndJoin k (MvPolynomial.monomial u c) =
        shiftedWeight k (fun j => u (Sum.inl j)) • MvPolynomial.monomial u c := by
    unfold cutAndJoin
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, AddMonoidAlgebra.coeffLinearEquiv_apply]
    change (Finsupp.lsum ℚ _) (Finsupp.single u c) = _
    rw [Finsupp.lsum_single]
    rfl
  rw [mono, hw]

lemma factor {m : ℕ} (v : Fin m → ℚ) (a : Fin m → ℕ) (i : Fin m) :
    ((a i : ℚ) + 1) * (∏ j, v j ^ Function.update a i (a i + 1) j /
      ((Function.update a i (a i + 1) j).factorial : ℚ)) =
    (∏ j, v j ^ a j / ((a j).factorial : ℚ)) * v i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => v j ^ a j / ((a j).factorial : ℚ))
        (Finset.mem_univ i)]
  simp only [Function.update_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  rw [Finset.prod_congr (s₂ := Finset.univ.erase i) (g := fun j => v j ^ a j /
      ((a j).factorial : ℚ)) rfl (fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])]
  field_simp

end OMA.Aux_mo_366918

open OMA.Aux_mo_366918

theorem OMA.solution : type_of% @OMA.S_mo_366918.main := by
  intro d
  refine ⟨nonzero d, ?_⟩
  intro m r a i
  have h : ((a i : ℚ) + 1) • seriesNumerator d r (Function.update a i (a i + 1)) =
      cutAndJoin (r i + 1) (seriesNumerator d r a) := by
    simp only [seriesNumerator, map_sum, Finset.smul_sum, map_smul, eigen, smul_smul]
    exact Finset.sum_congr rfl fun lam _ => congrArg
      (fun c : ℚ => c • pairAlternant (partitionExponent lam))
      (factor (fun j => completedCycleValue (r j + 1) lam) a i)
  unfold divideStaircases
  rw [← smul_div_assoc, ← h]
  rw [← smul_one_smul (Poly d) ((a i : ℚ) + 1), Algebra.smul_def,
    ← map_mul, smul_one_mul]
