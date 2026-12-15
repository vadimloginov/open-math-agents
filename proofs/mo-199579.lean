import OMAStatements.S_mo_199579
import Mathlib

-- Problem: mo-199579
-- Upstream: https://mathoverflow.net/questions/199579
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set OMA.S_mo_199579
open scoped BigOperators Topology

namespace OMA.Aux_mo_199579

variable {n d : ℕ}

lemma fan (p : Fin n → Heights d) :
    secondaryFan p = range (fun w => closure {v |
      supportProfile (evaluate p).range v = supportProfile (evaluate p).range w}) := by
  have h (w : Heights n) : liftedCells p w = supportProfile (evaluate p).range w := by
    ext S
    constructor
    · rintro ⟨a, ha, he⟩
      exact ⟨evaluate p a, ⟨a, rfl⟩, ha, he⟩
    · rintro ⟨_, ⟨a, rfl⟩, ha, he⟩
      exact ⟨a, ha, he⟩
  simp only [secondaryFan, h]

lemma shift (L : Submodule ℝ (Heights n)) (w b : Heights n) (hb : b ∈ L)
    (t : ℝ) (ht : 0 < t) :
    supportProfile L w ⊆ supportProfile L (t • w + b) := by
  rintro S ⟨a, ha, hw, he⟩
  refine ⟨t • a + b, L.add_mem (L.smul_mem t ha) hb, fun i => ?_, fun i => ?_⟩
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (hw i) ht.le) _
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_left_inj,
      mul_right_inj' ht.ne', he]

lemma common (L : Submodule ℝ (Heights n)) :
    (L : Set (Heights n)) = ⋂₀ range (fun w => closure {v |
      supportProfile L v = supportProfile L w}) := by
  apply Subset.antisymm
  · intro b hb
    apply mem_sInter.mpr
    rintro _ ⟨w, rfl⟩
    have hc : Continuous (fun t : ℝ => t • w + b) := by fun_prop
    have hl : Filter.Tendsto (fun t : ℝ => t • w + b) (𝓝[>] 0) (𝓝 b) := by
      simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    apply mem_closure_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    refine Subset.antisymm ?_ (shift L w b hb t ht)
    have h := shift L (t • w + b) (-(t⁻¹ • b)) (L.neg_mem (L.smul_mem _ hb))
      t⁻¹ (inv_pos.mpr ht)
    simpa [smul_add, inv_smul_smul₀ ht.ne'] using h
  · refine (sInter_subset_of_mem (mem_range_self (0 : Heights n))).trans ?_
    apply closure_minimal _ L.closed_of_finiteDimensional
    intro v hv
    have hu : univ ∈ supportProfile L (0 : Heights n) :=
      ⟨0, L.zero_mem, fun _ => le_rfl, fun _ => by simp⟩
    rw [← show supportProfile L v = supportProfile L 0 from hv] at hu
    obtain ⟨a, ha, _, he⟩ := hu
    exact (show a = v from funext fun i => (he i).mpr (mem_univ i)) ▸ ha

end OMA.Aux_mo_199579

open OMA.Aux_mo_199579

theorem OMA.solution : type_of% @OMA.S_mo_199579.main := by
  intro n d _ _ F _
  constructor
  · rintro ⟨p, ⟨hi, ⟨a, ha⟩, he⟩, rfl⟩
    rw [fan]
    refine ⟨(evaluate p).range, common _, ?_, ⟨a, funext ha⟩, ?_, rfl⟩
    · rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]
    · intro i
      obtain ⟨b, hb⟩ := he i
      exact ⟨evaluate p b, ⟨b, rfl⟩, hb⟩
  · rintro ⟨L, _, hd, hone, he, hf⟩
    let e := LinearEquiv.ofFinrankEq (R := ℝ) (Heights d) L (by
      rw [Module.finrank_pi, Fintype.card_fin, hd])
    let f := L.subtype.comp e.toLinearMap
    let p : Fin n → Heights d := fun i j => f (Pi.basisFun ℝ (Fin d) j) i
    have eq : evaluate p = f := by
      apply (Pi.basisFun ℝ (Fin d)).ext
      intro j
      ext i
      change pairing (Pi.basisFun ℝ (Fin d) j) (p i) = _
      simp [pairing, Pi.basisFun_apply, Pi.single_apply, p]
    have hr : (evaluate p).range = L := by
      rw [eq]
      ext b
      constructor
      · rintro ⟨a, rfl⟩
        exact (e a).property
      · intro hb
        exact ⟨e.symm ⟨b, hb⟩, congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)⟩
    refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [eq]
      exact Subtype.val_injective.comp e.injective
    · rw [← hr] at hone
      obtain ⟨a, ha⟩ := hone
      exact ⟨a, fun i => congrFun ha i⟩
    · intro i
      obtain ⟨b, hb, h⟩ := he i
      rw [← hr] at hb
      obtain ⟨a, rfl⟩ := hb
      exact ⟨a, h⟩
    · rw [fan, hr, hf]
