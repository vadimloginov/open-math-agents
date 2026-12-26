import OMAStatements.S_mo_444412
import Mathlib
-- mo-444412
-- UTC: 2026-12-26T14:34:47Z
-- SHA: 72beed9799d1c5cc08c3db0d646df601b44e3456
-- Model: GPT-6
-- Parameter count for X in Xie Jin's MathOverflow answer.
-- Still needed: the near-full rank bound for the sparse Y and the joint decomposition.
open OMA.S_mo_444412 MvPolynomial
theorem OMA.partial_1 {a b c : ℕ} (T : Tensor3 a b c)
    (h : AlgebraicIndependent ℚ (fun p : Fin a × Fin b × Fin c => T p.1 p.2.1 p.2.2)) :
    a * (b * c) ≤ rank T * (a + (b + c)) := by
  classical
  let S := {r : ℕ | ∃ (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ)
      (w : Fin r → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k}
  have ne : S.Nonempty := by
    let e := Fintype.equivFin (Fin b × Fin c)
    refine ⟨_, (fun l i => T i (e.symm l).1 (e.symm l).2),
      (fun l j => if (e.symm l).1 = j then 1 else 0),
      (fun l k => if (e.symm l).2 = k then 1 else 0), ?_⟩
    intro i j k
    rw [← Equiv.sum_comp e]
    simp [Fintype.sum_prod_type, mul_ite]
  obtain ⟨u,v,w,he⟩ := (show rank T ∈ S from Nat.sInf_mem ne)
  let I := Fin (rank T) × (Fin a ⊕ Fin b ⊕ Fin c)
  let z : I → ℂ := fun p => Sum.elim (u p.1) (Sum.elim (v p.1) (w p.1)) p.2
  let P : Fin a × Fin b × Fin c → MvPolynomial I ℚ := fun p =>
    ∑ l : Fin (rank T), X (l, Sum.inl p.1) * X (l, Sum.inr (Sum.inl p.2.1)) *
      X (l, Sum.inr (Sum.inr p.2.2))
  have hp : AlgebraicIndependent ℚ P := by
    apply AlgebraicIndependent.of_comp (aeval z)
    have eq : aeval z ∘ P = fun p : Fin a × Fin b × Fin c => T p.1 p.2.1 p.2.2 := by
      funext p
      rw [he]
      simp [P, z]
    rwa [eq]
  have bound := hp.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at bound
  simp [Cardinal.mk_fintype, I] at bound
  exact_mod_cast bound

