import OMAStatements.S_mo_325896
import Mathlib

-- Problem: mo-325896
-- Upstream: https://mathoverflow.net/questions/325896
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux325896

open OMA.S_mo_325896

variable (k : Type) [Field k] (p : ℕ)

noncomputable def hh : MvPolynomial (Fin 2) k := MvPolynomial.X 0 ^ p + MvPolynomial.X 1

noncomputable def psi : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X, -Polynomial.X ^ p]

noncomputable def iota : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k :=
  Polynomial.aeval (MvPolynomial.X 0)

lemma psi_iota : (psi k p).comp (iota k) = AlgHom.id k _ := by
  apply Polynomial.algHom_ext
  simp [psi, iota]

lemma psi_surj : Function.Surjective (psi k p) := fun q =>
  ⟨iota k q, DFunLike.congr_fun (psi_iota k p) q⟩

lemma ker_psi : RingHom.ker (psi k p) = Ideal.span {hh k p} := by
  apply le_antisymm
  · intro q hq
    have key : (Ideal.Quotient.mkₐ k (Ideal.span {hh k p})).comp ((iota k).comp (psi k p))
        = Ideal.Quotient.mkₐ k (Ideal.span {hh k p}) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [psi, iota]
      · simp only [psi, iota, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        apply Ideal.Quotient.eq.mpr
        have : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k))
            ((MvPolynomial.aeval ![(Polynomial.X : Polynomial k), -Polynomial.X ^ p])
              (MvPolynomial.X ((1 : Fin 2)) : MvPolynomial (Fin 2) k)) - MvPolynomial.X 1
            = -(hh k p) := by
          simp [hh]
          ring
        have h3 : -(hh k p) ∈ Ideal.span {hh k p} := neg_mem (Ideal.subset_span rfl)
        rw [← this] at h3
        exact h3
    have h2 := DFunLike.congr_fun key q
    rw [RingHom.mem_ker] at hq
    simp only [AlgHom.comp_apply, hq, map_zero] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2.symm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [RingHom.mem_ker, psi, hh]

noncomputable def aa : Polynomial (Polynomial k) :=
  Polynomial.C Polynomial.X + Polynomial.X ^ p

noncomputable def back : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  MvPolynomial.aeval ![aa k p, Polynomial.X - (aa k p) ^ p]

noncomputable def fwd : Polynomial (Polynomial k) →ₐ[k] MvPolynomial (Fin 2) k :=
  Polynomial.aevalTower (Polynomial.aeval (f1 k p)) (g k p)

lemma back_g : back k p (g k p) = Polynomial.X := by
  simp [back, g]

lemma back_f1 : back k p (f1 k p) = Polynomial.C Polynomial.X := by
  have h := back_g k p
  simp only [f1, map_sub, map_pow, h]
  simp [back, aa]

lemma fwd_back : (fwd k p).comp (back k p) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [fwd, back, aa, f1]
  · simp [fwd, back, aa, f1, g]

lemma back_fwd : (back k p).comp (fwd k p) = AlgHom.id k _ := by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext
    simp [fwd, back_f1]
  · simp [fwd, back_g]

noncomputable def ee : Polynomial (Polynomial k) ≃ₐ[k] MvPolynomial (Fin 2) k :=
  AlgEquiv.ofAlgHom (fwd k p) (back k p) (fwd_back k p) (back_fwd k p)

lemma aeval_f1_inj : Function.Injective (Polynomial.aeval (f1 k p) : Polynomial k →ₐ[k] _) := by
  have h : (Polynomial.aeval (f1 k p) : Polynomial k →ₐ[k] _) =
      (fwd k p).comp Polynomial.CAlgHom := by
    apply Polynomial.algHom_ext
    simp [fwd]
  rw [h]
  have : Function.Injective (fwd k p) := (ee k p).injective
  exact this.comp Polynomial.C_injective

lemma part1 [Fact p.Prime] [CharP k p] : f1 k p ^ p + f2 k p = 0 := by
  unfold f1 f2
  rw [sub_pow_char, ← pow_mul, ← sq]
  simp only [g]
  ring

end OMA.Aux325896

open OMA.S_mo_325896 OMA.Aux325896 in
theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  intro k _ p _ _
  refine ⟨part1 k p, ⟨ee k p, ?_, ?_⟩, ?_, ⟨?_⟩⟩
  · simp [ee, fwd]
  · simp [ee, fwd]
  · have hf2 : f2 k p = -(f1 k p) ^ p := by
      have := part1 k p
      linear_combination this
    have hc : (MvPolynomial.aeval ![f1 k p, f2 k p] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) =
        (Polynomial.aeval (f1 k p)).comp (psi k p) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [psi]
      · simp [psi, hf2]
    rw [hc]
    change _ = Ideal.span {hh k p}
    rw [← ker_psi]
    ext q
    simp only [RingHom.mem_ker, AlgHom.comp_apply]
    constructor
    · intro h
      exact aeval_f1_inj k p (by simpa using h)
    · intro h
      simp [h]
  · exact (Ideal.quotientEquivAlgOfEq k (ker_psi k p).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (psi_surj k p))
