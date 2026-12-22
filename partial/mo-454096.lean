import OMAStatements.S_mo_454096
import Mathlib

-- ID: mo-454096
-- UTC: 2026-12-22T21:07:22Z
-- SHA: 14456ad7bf66bccfcdcbffefc485e457f2746a98
-- Model: GPT-6
-- The normalized asymptotic and its error bound remain to be proved.

open NumberField OMA.S_mo_454096

theorem OMA.partial_1 (K : Type*) [Field K] [NumberField K] (m n k : ℕ) (T : ℝ) :
    (countedMatrices K m n k T).Finite := by
  classical
  let := Fintype.ofFinite (K →+* ℂ)
  let S := {x : K | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ T}
  have hs : S.Finite := Embeddings.finite_of_norm_le K ℂ T
  let := hs.fintype
  let f : countedMatrices K m n k T → Fin m → Fin n → S :=
    fun A i j => ⟨(A.val i j : K), (A.val i j).property, by
      intro σ
      refine le_trans ?_ A.property.2
      unfold archimedeanNorm
      apply Real.le_sqrt_of_sq_le
      refine le_trans ?_ (Finset.single_le_sum (f := fun τ : K →+* ℂ =>
        ∑ p : Fin m, ∑ q : Fin n, ‖τ (A.val p q : K)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ σ))
      refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin m =>
        ∑ q : Fin n, ‖σ (A.val p q : K)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun q : Fin n => ‖σ (A.val i q : K)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ j)⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro A B h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun x : S => x.val) (congrFun (congrFun h i) j)
