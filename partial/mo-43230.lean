import Mathlib
-- ID: mo-43230
-- UTC: 2026-12-22T16:54:38Z
-- Source: 8e665d6b97c08d4b360339a4921233b4003f6d56
-- Upstream: 45681cd8022b09e8996ae0d842660434de29cded
-- Model: GPT-6
-- Missing step: spread the given finite etale cover to a finite type K-algebra R
-- and show that its L-fibers are isomorphic over C_L on a nonempty principal open.
-- The first lemma finds a K-point in this open even for coefficients in L.
-- The second specializes the family there and identifies the resulting base change.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem OMA.partial_1 {K L R : Type u} [Field K] [IsAlgClosed K] [Field L]
    [Algebra K L] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    {n : ℕ} (a : Fin n → R) (c : Fin n → L) (p : R →ₐ[K] L)
    (hp : ∑ i, p (a i) * c i ≠ 0) :
    ∃ q : R →ₐ[K] K, ∑ i, algebraMap K L (q (a i)) * c i ≠ 0 := by
  classical
  by_contra! h
  have vanish (φ : L →ₗ[K] K) : ∑ i, (φ (c i)) • p (a i) = 0 := by
    let x := ∑ i, φ (c i) • a i
    have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
    have hx : x ∈ (⊥ : Ideal R).radical := by
      rw [Ideal.radical_eq_jacobson]
      apply Ideal.mem_sInf.mpr
      intro m hm
      have : m.IsMaximal := hm.2
      let := Ideal.Quotient.field m
      have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
      let e := AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ m))
        (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K))
      let q := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
      have hq : q x = 0 := by
        have hh := congrArg φ (h q)
        simp only [← Algebra.smul_def, map_sum, map_smul, smul_eq_mul, map_zero] at hh
        simpa [x, map_smul, mul_comm] using hh
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact e.symm.injective (hq.trans (map_zero e.symm).symm)
    have hnil : IsNilpotent x := by
      obtain ⟨k,hk⟩ := hx
      exact ⟨k, Ideal.mem_bot.mp hk⟩
    simpa [x, map_smul] using (hnil.map p).eq_zero
  let b := Module.Free.chooseBasis K L
  let s := Finset.univ.biUnion fun i => (b.repr (c i)).support
  have expand (i : Fin n) : ∑ j ∈ s, b.coord j (c i) • b j = c i := by
    conv_rhs => rw [← b.linearCombination_repr (c i), Finsupp.linearCombination_apply, Finsupp.sum]
    change ∑ j ∈ s, b.repr (c i) j • b j = _
    symm
    apply Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (b.repr (c i)).support)
      (Finset.mem_univ i))
    intro j _ hj
    rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
  apply hp
  calc
    _ = ∑ i, p (a i) * ∑ j ∈ s, b.coord j (c i) • b j := by simp_rw [expand]
    _ = ∑ j ∈ s, (∑ i, b.coord j (c i) • p (a i)) * b j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp only [vanish, zero_mul, Finset.sum_const_zero]

theorem OMA.partial_2 {K L R : Type u} [Field K] [IsAlgClosed K] [Field L]
    [Algebra K L] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    {n : ℕ} (a : Fin n → R) (c : Fin n → L) (p : R →ₐ[K] L)
    (hp : ∑ i, p (a i) * c i ≠ 0)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of K)) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let r := Spec.map (CommRingCat.ofHom (algebraMap K R))
    let π := pullback.fst f b
    ∀ {V W : Scheme.{u}} (h : V ⟶ pullback f b) (g : W ⟶ pullback f r),
      IsFinite g → Etale g →
      (∀ t : R →ₐ[K] L, ∑ i, t (a i) * c i ≠ 0 →
        ∃ j : pullback f b ⟶ pullback f r,
          j ≫ pullback.fst f r = π ∧
          j ≫ pullback.snd f r = pullback.snd f b ≫ Spec.map (CommRingCat.ofHom t.toRingHom) ∧
          ∃ e : V ≅ pullback g j, e.hom ≫ pullback.snd g j = h) →
      ∃ (Y : Scheme.{u}) (d : Y ⟶ C), IsFinite d ∧ Etale d ∧
        ∃ e : V ≅ pullback d π, e.hom ≫ pullback.snd d π = h := by
  intro b r π V W h g hg eg iso
  obtain ⟨q,hq⟩ := OMA.partial_1 a c p hp
  let t := (Algebra.ofId K L).comp q
  obtain ⟨j,hj,hj',e,he⟩ := iso t hq
  let z := Spec.map (CommRingCat.ofHom q.toRingHom)
  have hz : z ≫ r = 𝟙 _ := by
    unfold z r
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact q.commutes x
  let s : C ⟶ pullback f r := pullback.lift (𝟙 C) (f ≫ z) (by simp [hz])
  have ht : Spec.map (CommRingCat.ofHom t.toRingHom) = b ≫ z := by
    unfold b z
    rw [← Spec.map_comp]
    rfl
  have hjj : j = π ≫ s := by
    apply pullback.hom_ext
    · rw [hj, Category.assoc]
      unfold s
      rw [pullback.lift_fst, Category.comp_id]
    · rw [hj', ht]
      simp only [s, π, Category.assoc, pullback.lift_snd, pullback.condition_assoc]
  subst j
  refine ⟨_, pullback.snd g s, inferInstance, inferInstance,
    e ≪≫ (pullbackLeftPullbackSndIso g s π).symm, ?_⟩
  simp [he]

