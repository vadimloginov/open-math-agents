import OMAStatements.S_mse_3676029
import Mathlib

-- Problem: mse-3676029
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux
open OMA.S_mse_3676029 DirectSum

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  (𝒜 : ℕ → Submodule A R) [GradedAlgebra 𝒜] (d : ℕ)

lemma mem_ver {k : ℕ} {x : R} (hx : x ∈ 𝒜 (d * k)) : x ∈ veroneseSubalgebra 𝒜 d :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨k, hx⟩)

lemma pow_mem_ver {i : ℕ} {x : R} (hx : x ∈ 𝒜 i) : x ^ d ∈ veroneseSubalgebra 𝒜 d := by
  apply mem_ver 𝒜 d (k := i)
  have := SetLike.pow_mem_graded d hx
  simpa [smul_eq_mul] using this

lemma integral (hd : 0 < d) : Algebra.IsIntegral (veroneseSubalgebra 𝒜 d) R := by
  refine ⟨fun r => ?_⟩
  induction r using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact isIntegral_zero
  | homogeneous x =>
    apply IsIntegral.of_pow hd
    exact isIntegral_algebraMap (R := veroneseSubalgebra 𝒜 d) (x := ⟨_, pow_mem_ver 𝒜 d x.2⟩)
  | add a b ha hb => exact ha.add hb

noncomputable def pr : R →ₗ[A] R :=
  (DirectSum.toModule A ℕ R (fun i => if d ∣ i then (𝒜 i).subtype else 0)).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

lemma pr_hom {i : ℕ} {x : R} (hx : x ∈ 𝒜 i) : pr 𝒜 d x = if d ∣ i then x else 0 := by
  lift x to 𝒜 i using hx
  simp only [pr, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_coe]
  erw [DirectSum.toModule_lof]
  split_ifs <;> simp

lemma pr_mem (r : R) : pr 𝒜 d r ∈ veroneseSubalgebra 𝒜 d := by
  induction r using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero]; exact zero_mem _
  | @homogeneous i x =>
    rw [pr_hom 𝒜 d x.2]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      exact mem_ver 𝒜 d x.2
    · exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

lemma pr_mul {s : R} (hs : s ∈ veroneseSubalgebra 𝒜 d) : ∀ r, pr 𝒜 d (s * r) = s * pr 𝒜 d r := by
  unfold veroneseSubalgebra at hs
  induction hs using Algebra.adjoin_induction with
  | mem s hs =>
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hs
    intro r
    induction r using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i x =>
      rw [pr_hom 𝒜 d x.2, pr_hom 𝒜 d (SetLike.mul_mem_graded hk x.2)]
      have : d ∣ d * k + i ↔ d ∣ i := Nat.dvd_add_right (dvd_mul_right d k)
      simp only [this]
      split_ifs <;> simp
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
  | algebraMap a => intro r; rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  | add a b _ _ ha hb => intro r; rw [add_mul, map_add, ha, hb, add_mul]
  | mul a b _ _ ha hb => intro r; rw [mul_assoc, ha, hb, mul_assoc]

lemma pr_self {s : R} (hs : s ∈ veroneseSubalgebra 𝒜 d) : pr 𝒜 d s = s := by
  have h := pr_mul 𝒜 d hs 1
  rwa [pr_hom 𝒜 d (SetLike.one_mem_graded 𝒜), if_pos (dvd_zero d), mul_one] at h

noncomputable def prS : R →ₗ[veroneseSubalgebra 𝒜 d] veroneseSubalgebra 𝒜 d where
  toFun r := ⟨pr 𝒜 d r, pr_mem 𝒜 d r⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' s r := Subtype.ext (pr_mul 𝒜 d s.2 r)

lemma exists_gens (h : Algebra.FiniteType A R) : ∃ U : Set R, U.Finite ∧
    (∀ u ∈ U, ∃ i, u ∈ 𝒜 i) ∧ Algebra.adjoin A U = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := h.out
  refine ⟨⋃ r ∈ t, (fun i => (decompose 𝒜 r i : R)) '' ((decompose 𝒜 r).support : Set ℕ),
    ?_, ?_, ?_⟩
  · exact t.finite_toSet.biUnion fun r _ => (Finset.finite_toSet _).image _
  · intro u hu
    simp only [Set.mem_iUnion] at hu
    obtain ⟨r, _, i, _, rfl⟩ := hu
    exact ⟨i, (decompose 𝒜 r i).2⟩
  · rw [eq_top_iff, ← ht]
    refine Algebra.adjoin_le fun r hr => ?_
    rw [SetLike.mem_coe, ← DirectSum.sum_support_decompose 𝒜 r]
    refine sum_mem fun i hi => Algebra.subset_adjoin ?_
    simp only [Set.mem_iUnion]
    exact ⟨r, hr, i, hi, rfl⟩

lemma ver_ft (hd : 0 < d) (h : Algebra.FiniteType A R) :
    Algebra.FiniteType A (veroneseSubalgebra 𝒜 d) := by
  obtain ⟨U, hU, hh, htop⟩ := exists_gens 𝒜 h
  let G : Set (veroneseSubalgebra 𝒜 d) := Subtype.val ⁻¹' ((fun u : R => u ^ d) '' U)
  have hG : G.Finite := (hU.image _).preimage Subtype.val_injective.injOn
  let B : Subalgebra A (veroneseSubalgebra 𝒜 d) := Algebra.adjoin A G
  have hB : Algebra.FiniteType A B :=
    (Subalgebra.fg_iff_finiteType B).1 (Subalgebra.fg_def.2 ⟨G, hG, rfl⟩)
  have hint : Algebra.IsIntegral B R := by
    refine ⟨fun r => ?_⟩
    have hr : r ∈ Algebra.adjoin A U := htop ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨i, hi⟩ := hh u hu
      apply IsIntegral.of_pow hd
      exact isIntegral_algebraMap (R := B)
        (x := ⟨⟨u ^ d, pow_mem_ver 𝒜 d hi⟩, Algebra.subset_adjoin ⟨u, hu, rfl⟩⟩)
    | algebraMap a =>
      rw [IsScalarTower.algebraMap_apply A B R]
      exact isIntegral_algebraMap
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  have h1 : Algebra.FiniteType B R := Algebra.FiniteType.of_restrictScalars_finiteType A B R
  have h2 : Module.Finite B R := Algebra.IsIntegral.finite
  have h3 : Module.Finite B (veroneseSubalgebra 𝒜 d) :=
    Module.Finite.of_surjective ((prS 𝒜 d).restrictScalars B)
      fun s => ⟨s, Subtype.ext (pr_self 𝒜 d s.2)⟩
  exact Algebra.FiniteType.trans hB inferInstance

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mse_3676029.main := by
  intro A R _ _ _ 𝒜 _ d hd
  have hi := OMA.Aux.integral 𝒜 d hd
  refine ⟨hi, fun h => ⟨OMA.Aux.ver_ft 𝒜 d hd h, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · have : Algebra.FiniteType (OMA.S_mse_3676029.veroneseSubalgebra 𝒜 d) R :=
      Algebra.FiniteType.of_restrictScalars_finiteType A _ R
    exact Algebra.IsIntegral.finite
  · exact Algebra.FiniteType.trans h1 inferInstance
