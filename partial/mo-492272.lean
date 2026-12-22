import OMAStatements.S_mo_492272
import Mathlib
-- ID: mo-492272
-- UTC: 2026-12-22T20:22:20Z
-- SHA: ddf62d31253eb7f724a72a98cc0edf1c7c5f250f
-- Local statement commit: 10ff885ab345bedb263c774865ad63dce62f67a5
-- Model: GPT-6
-- The missing case is a finite faithfully flat algebra without a module splitting.
-- For a projective algebra extend multiplication by the identity on the kernel.
open OMA.S_mo_492272

theorem OMA.partial_1 (A B : Type) [CommRing A] [CommRing B]
    [TopologicalSpace A] [IsTopologicalRing A]
    [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
    [FaithfulSMul A B] [Module.Projective A B]
    (ht : NaturalTopology A B) (hu : HasTateUnit B) : HasTateUnit A := by
  classical
  obtain ⟨n, q, hq⟩ := ht
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq.surjective
  have qs (b : B) : q (s b) = b := DFunLike.congr_fun hs b
  have cs : Continuous s := hq.continuous_iff.mpr
    (IsModuleTopology.continuous_of_linearMap (s.comp q))
  let T (b : B) : Module.End A (Fin n → A) :=
    (s.comp ((LinearMap.mulLeft A b).comp q)) + (LinearMap.id - s.comp q)
  have app (b : B) (v : Fin n → A) : T b v = s (b * q v) + (v - s (q v)) := rfl
  have qt (b : B) (v : Fin n → A) : q (T b v) = b * q v := by
    rw [app, map_add, map_sub, qs, qs, sub_self, add_zero]
  let F : B →* Module.End A (Fin n → A) :=
    { toFun := T
      map_one' := by
        apply LinearMap.ext
        intro v
        rw [app, one_mul]
        change _ = v
        abel
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro v
        change T (a * b) v = T a (T b v)
        rw [app, app, qt, app, mul_assoc]
        abel }
  let D := LinearMap.det.comp F
  have dc : Continuous D := by
    change Continuous (fun b => LinearMap.det (T b))
    simp_rw [← LinearMap.det_toMatrix']
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix'_apply, app, Pi.add_apply]
    exact ((continuous_apply i).comp (cs.comp (continuous_id.mul continuous_const))).add
      continuous_const
  have dz : D 0 = 0 := by
    let M := LinearMap.toMatrix' (T 0)
    have h (v : Fin n → A) : q (M.mulVec v) = 0 := by
      change q (Matrix.toLin' (LinearMap.toMatrix' (T 0)) v) = 0
      simp only [Matrix.toLin'_toMatrix', qt, zero_mul]
    have he := h (M.adjugate.mulVec (s 1))
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, map_smul, qs, Algebra.smul_def, mul_one] at he
    apply FaithfulSMul.algebraMap_injective A B
    rw [map_zero (algebraMap A B)]
    change algebraMap A B (LinearMap.det (T 0)) = 0
    rwa [← LinearMap.det_toMatrix']
  obtain ⟨u, hu⟩ := hu
  refine ⟨Units.map D u, ?_⟩
  change Filter.Tendsto (fun n : ℕ => D (u : B) ^ n) _ _
  simp_rw [← map_pow]
  exact (dz ▸ dc.tendsto 0 : Filter.Tendsto D (nhds 0) (nhds 0)).comp hu

theorem OMA.partial_2 (A B : Type) [CommRing A] [CommRing B]
    [TopologicalSpace A] [IsTopologicalRing A]
    [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [Module.FinitePresentation A B]
    (ht : NaturalTopology A B) (hu : HasTateUnit B) : HasTateUnit A := by
  let : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  exact OMA.partial_1 A B ht hu

-- Under the original assumptions the topologically nilpotent elements generate
-- the unit ideal. It remains to produce a single unit among them.
theorem OMA.partial_3 (A B : Type) [CommRing A] [CommRing B]
    [TopologicalSpace A] [IsTopologicalRing A]
    [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] (ha : Huber A)
    (ht : NaturalTopology A B) (hu : HasTateUnit B) :
    Ideal.span {a : A | IsTopologicallyNilpotent a} = ⊤ := by
  obtain ⟨R, I, hopen, _, had⟩ := ha
  obtain ⟨n, q, hq⟩ := ht
  obtain ⟨u, hu⟩ := hu
  let J := Ideal.span {a : A | IsTopologicallyNilpotent a}
  have ad : IsAdic I := had
  have hj : (J : Set A) ∈ nhds 0 := by
    have h : Subtype.val '' (I : Set R) ∈ nhds (↑(0 : R) : A) := by
      apply hopen.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr
      simpa using ad.hasBasis_nhds_zero.mem_of_mem (i := 1) trivial
    apply Filter.mem_of_superset h
    rintro _ ⟨x, hx, rfl⟩
    apply Ideal.subset_span
    have hn : IsTopologicallyNilpotent x := by
      apply ad.hasBasis_nhds_zero.tendsto_right_iff.mpr
      intro k _
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      exact Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hx m)
    exact IsTopologicallyNilpotent.map (φ := R.subtype) continuous_subtype_val hn
  have hv : {v : Fin n → A | ∀ i, v i ∈ J} ∈ nhds 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt hj
  have ho : IsOpenMap q :=
    (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap
  have hw := ho.image_mem_nhds hv
  rw [map_zero] at hw
  obtain ⟨k, v, hv, he⟩ := hu.exists_pow_mem_of_mem_nhds hw
  have htop : J.map (algebraMap A B) = ⊤ := by
    apply Ideal.eq_top_of_isUnit_mem _ _ (u.isUnit.pow k)
    rw [← he]
    have exp : v = ∑ i, v i • (Pi.single i (1 : A) : Fin n → A) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [exp, map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hv i))
  change J = ⊤
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) J, htop, Ideal.comap_top]
