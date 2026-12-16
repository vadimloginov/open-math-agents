import OMAStatements.S_mo_58945
import Mathlib

-- Problem: mo-58945
-- Upstream: https://mathoverflow.net/questions/58945
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial OMA.S_mo_58945 in
theorem OMA.inBasis_ne_zero {K : Type} [Field K] (b : Module.Basis (Fin 4) K (V K))
    (f : ProjectivePolynomial K) (hf : f ≠ 0) : inBasis b f ≠ 0 := by
  intro h
  apply hf
  let g : ProjectivePolynomial K →ₐ[K] ProjectivePolynomial K :=
    aeval fun k => ∑ l, C (b.toMatrix (Pi.basisFun K (Fin 4)) k l) * X l
  have hc : g.comp (inBasis b) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    have hM := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin 4)) b
    have h1 : ∀ l, ∑ k, b k j * b.toMatrix (Pi.basisFun K (Fin 4)) k l
        = if j = l then 1 else 0 := by
      intro l
      have := congrFun (congrFun hM j) l
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro k _
      simp [Module.Basis.toMatrix_apply]
    have h2 : g (inBasis b (X j)) = ∑ k, C (b k j) *
        ∑ l, C (b.toMatrix (Pi.basisFun K (Fin 4)) k l) * X l := by
      simp only [inBasis, aeval_X, map_sum, map_mul, g]
      apply Finset.sum_congr rfl
      intro k _
      rw [aeval_C]
      rfl
    rw [AlgHom.comp_apply, h2]
    simp only [Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, h1]
    simp
  have := congrArg (fun q => q f) hc
  simp only [AlgHom.comp_apply, h, map_zero, AlgHom.id_apply] at this
  exact this.symm

open MvPolynomial OMA.S_mo_58945 in
theorem OMA.solution : type_of% @OMA.S_mo_58945.main := by
  intro K _ p _ _
  constructor
  · intro hs
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hs)
    have hp : ∀ i, φ (p i) = 0 := fun i => hle (Submodule.subset_span ⟨i, rfl⟩)
    have hv : ∀ v : V K, ∑ k, φ (Pi.single k 1) * v k = φ v := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_eq_mul, mul_comm]
      congr 2
      ext i
      simp [Pi.single_apply, eq_comm]
    refine ⟨1, fun _ => 1, Or.inl one_ne_zero,
      ⟨∑ k, C (φ (Pi.single k 1)) * X k, ?_, ?_, ?_⟩, ?_⟩
    · intro h0
      apply hφ
      apply LinearMap.ext
      intro v
      have := congrArg (aeval v) h0
      simp only [map_sum, map_mul, aeval_C, aeval_X, map_zero] at this
      rw [← hv v]
      exact this
    · apply IsHomogeneous.sum
      intro k _
      simpa using (isHomogeneous_C (Fin 4) (φ (Pi.single k 1))).mul (isHomogeneous_X K k)
    · intro b i j hb a ha
      have he : inBasis b (∑ k, C (φ (Pi.single k 1)) * X k) = ∑ l, C (φ (b l)) * X l := by
        have h2 : inBasis b (∑ k, C (φ (Pi.single k 1)) * X k) =
            ∑ k, C (φ (Pi.single k 1)) * ∑ l, C (b l k) * X l := by
          simp only [inBasis, map_sum, map_mul, aeval_X]
          apply Finset.sum_congr rfl
          intro k _
          rw [aeval_C]
          rfl
        rw [h2]
        simp only [Finset.mul_sum, ← mul_assoc, ← C_mul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, ← map_sum, hv]
      rw [he, mem_support_iff, coeff_sum] at ha
      obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      rw [coeff_C_mul, coeff_X] at hl
      have h3 : Finsupp.single l 1 = a := by
        by_contra h
        simp [h] at hl
      have h4 : l ≠ j := by
        rintro rfl
        rw [hb, hp] at hl
        simp at hl
      rw [← h3, Finsupp.single_eq_of_ne (by first | exact h4 | exact h4.symm)]
      simp
    · simp [anticanonicalSquarePairing]
  · rintro ⟨d, m, hne, ⟨f, hf0, hfh, hf⟩, hz⟩ hs
    have hli : LinearIndependent K p :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge (by simp)
    let b := Module.Basis.mk hli hs.ge
    have hb : ∀ i, b i = p i := fun i => by simp [b]
    obtain ⟨a, ha⟩ := support_nonempty.mpr (OMA.inBasis_ne_zero b f hf0)
    have hh : (inBasis b f).IsHomogeneous (1 * d) := by
      apply IsHomogeneous.aeval hfh
      intro j
      apply IsHomogeneous.sum
      intro k _
      simpa using (isHomogeneous_C (Fin 4) (b k j)).mul (isHomogeneous_X K k)
    have hd : ∑ i, a i = d := by
      have := hh (mem_support_iff.mp ha)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
      simpa using this
    have hi := fun i => hf b i i (hb i) a ha
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    have h3 := hi 3
    simp only [anticanonicalSquarePairing, Fin.sum_univ_four] at hz hd
    have hd0 : d = 0 := by omega
    rcases hne with h | h
    · exact h hd0
    · apply h
      funext i
      fin_cases i <;> simp <;> omega
