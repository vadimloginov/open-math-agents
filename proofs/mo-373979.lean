import OMAStatements.S_mo_373979
import Mathlib

-- Problem: mo-373979
-- Upstream: https://mathoverflow.net/questions/373979
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_373979

open IsLocalRing
open scoped TensorProduct

variable (k H K : Type) [Field k] [CommRing H] [IsLocalRing H] [Algebra k H]
  [Field K] [Algebra k K]

noncomputable def J : Ideal (H ⊗[k] K) :=
  (maximalIdeal H).map (algebraMap H (H ⊗[k] K))

theorem quotient_surj
    (hs : Function.Surjective ((IsLocalRing.residue H).comp (algebraMap k H))) :
    Function.Surjective (fun c : K =>
      Ideal.Quotient.mk (J k H K) (1 ⊗ₜ[k] c)) := by
  let q := Ideal.Quotient.mk (J k H K)
  let r : K →+* (H ⊗[k] K) ⧸ J k H K :=
    q.comp (Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K).toRingHom
  have hq : ∀ t : H ⊗[k] K, ∃ c : K, r c = q t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
      obtain ⟨s, hs⟩ := hs (residue H a)
      have hd : a - algebraMap k H s ∈ maximalIdeal H := by
        rw [← residue_eq_zero_iff, map_sub]
        exact sub_eq_zero.mpr hs.symm
      have he : q (a ⊗ₜ[k] (1 : K)) =
          q (algebraMap k H s ⊗ₜ[k] (1 : K)) := by
        apply Ideal.Quotient.eq.mpr
        rw [← TensorProduct.sub_tmul]
        exact Ideal.mem_map_of_mem (algebraMap H (H ⊗[k] K)) hd
      have he' : q (a ⊗ₜ[k] (1 : K)) = r (algebraMap k K s) := by
        rw [he]
        change q (algebraMap k H s ⊗ₜ[k] (1 : K)) =
          q ((1 : H) ⊗ₜ[k] algebraMap k K s)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]
      use algebraMap k K s * b
      rw [map_mul, ← he']
      change q (a ⊗ₜ[k] (1 : K)) * q ((1 : H) ⊗ₜ[k] b) = q (a ⊗ₜ[k] b)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [map_add, map_add, hc, hd]⟩
  intro x
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hq t

theorem maximal_eq_J [Algebra.IsAlgebraic k K]
    (hs : Function.Surjective ((IsLocalRing.residue H).comp (algebraMap k H)))
    (M : Ideal (H ⊗[k] K)) [M.IsMaximal] : M = J k H K := by
  have hm : M.comap (algebraMap H (H ⊗[k] K)) = maximalIdeal H :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  have hj : J k H K ≤ M := Ideal.map_le_iff_le_comap.mpr hm.ge
  apply le_antisymm _ hj
  intro t ht
  obtain ⟨c, hc⟩ := quotient_surj k H K hs (Ideal.Quotient.mk (J k H K) t)
  have hd := Ideal.Quotient.eq.mp hc.symm
  have hcM : (1 : H) ⊗ₜ[k] c ∈ M := by
    rw [← sub_sub_cancel t ((1 : H) ⊗ₜ[k] c)]
    exact M.sub_mem ht (hj hd)
  have hc0 : c = 0 := by
    by_contra h
    have hu : IsUnit ((1 : H) ⊗ₜ[k] c) :=
      (Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K).isUnit_map (isUnit_iff_ne_zero.mpr h)
    exact Ideal.IsMaximal.ne_top (show M.IsMaximal from inferInstance)
      (M.eq_top_of_isUnit_mem hcM hu)
  simpa [hc0] using hd

theorem local_tensor [Algebra.IsAlgebraic k K]
    (hs : Function.Surjective ((IsLocalRing.residue H).comp (algebraMap k H))) :
    IsLocalRing (H ⊗[k] K) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (H ⊗[k] K)
  let := hM
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨M, hM, ?_⟩
  intro N hN
  let := hN
  exact (maximal_eq_J k H K hs N).trans (maximal_eq_J k H K hs M).symm

end OMA.Aux_mo_373979

theorem OMA.solution : type_of% @OMA.S_mo_373979.main := by
  constructor
  · intro k H K _ _ _ _ _ _ _ hs
    exact OMA.Aux_mo_373979.local_tensor k H K hs
  constructor
  · intro k H K B _ _ _ _ _ _ _ _ _ _ hs φ σ hφ
    let := OMA.Aux_mo_373979.local_tensor k H K hs
    let Φ := Algebra.TensorProduct.lift φ σ (fun _ _ => Commute.all _ _)
    have hlocal : IsLocalHom Φ := by
      have he := OMA.Aux_mo_373979.maximal_eq_J k H K hs
        (IsLocalRing.maximalIdeal (TensorProduct k H K))
      have hring : IsLocalHom Φ.toRingHom := by
        apply (IsLocalRing.local_hom_TFAE Φ.toRingHom).out 3 0 |>.mp
        rw [he, OMA.Aux_mo_373979.J, Ideal.map_le_iff_le_comap]
        intro x hx
        change Φ (TensorProduct.tmul k x 1) ∈ IsLocalRing.maximalIdeal B
        have hm : φ x ∈ IsLocalRing.maximalIdeal B :=
          fun hu => hx (hφ.map_nonunit x hu)
        simpa [Φ] using hm
      exact ⟨hring.map_nonunit⟩
    refine ⟨Φ, ⟨?_, ?_, hlocal⟩, ?_⟩
    · intro h
      simp [Φ]
    · intro c
      simp [Φ]
    · intro ψ hψ
      apply Algebra.TensorProduct.ext
      · ext x
        simpa [Φ] using hψ.1 x
      · ext x
        simpa [Φ] using hψ.2.1 x
  · intro h
    let := h
    let f : TensorProduct ℝ ℂ ℂ →ₐ[ℝ] ℂ :=
      Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all _ _)
    let g : TensorProduct ℝ ℂ ℂ →ₐ[ℝ] ℂ :=
      Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom (fun _ _ => Commute.all _ _)
    have hf : Function.Surjective f := fun z => ⟨TensorProduct.tmul ℝ z 1, by simp [f]⟩
    have hg : Function.Surjective g := fun z => ⟨TensorProduct.tmul ℝ z 1, by simp [g]⟩
    have hfm := RingHom.ker_isMaximal_of_surjective f hf
    have hgm := RingHom.ker_isMaximal_of_surjective g hg
    have he := (IsLocalRing.eq_maximalIdeal hfm).trans (IsLocalRing.eq_maximalIdeal hgm).symm
    let t := TensorProduct.tmul ℝ Complex.I 1 - TensorProduct.tmul ℝ 1 Complex.I
    have ht : t ∈ RingHom.ker f.toRingHom := by simp [t, f]
    have ht' : t ∈ RingHom.ker g.toRingHom := he ▸ ht
    simp [t, g] at ht'
