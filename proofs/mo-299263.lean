import OMAStatements.S_mo_299263
import Mathlib
-- ID: mo-299263
-- UTC: 2026-12-22T13:19:11Z
-- SHA: 4cc3f1405f57d81da551fcf9139cee1d0f539f7e
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_299263.main := by
  intro E _ _ _ A B ha hb
  let I := A ⊓ B
  let C := B ⊓ Iᗮ
  have : CompleteSpace A := ha.completeSpace_coe
  have : CompleteSpace I := (ha.inter hb).completeSpace_coe
  have : CompleteSpace C := (hb.inter I.isClosed_orthogonal).completeSpace_coe
  let P := Aᗮ.starProjection
  let f : C →L[ℂ] E := P.comp C.subtypeL
  have ker (x : E) : P x = 0 ↔ x ∈ A := by
    change Aᗮ.starProjection x = 0 ↔ _
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
      Submodule.starProjection_eq_self_iff]
  have inj : Function.Injective f := by
    intro x y he
    have hz : f (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hm : ((x - y : C) : E) ∈ I ⊓ Iᗮ :=
      ⟨⟨(ker _).mp hz, (x-y).property.1⟩, (x-y).property.2⟩
    rw [I.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
    exact sub_eq_zero.mp (Subtype.ext hm)
  have pre (x : E) : x ∈ A ⊔ B ↔ P x ∈ Set.range f := by
    constructor
    · intro hx
      obtain ⟨a, ha', b, hb', rfl⟩ := Submodule.mem_sup.mp hx
      have hi := I.starProjection_apply_mem b
      refine ⟨⟨b - I.starProjection b, B.sub_mem hb' hi.2,
        Submodule.sub_starProjection_mem_orthogonal _⟩, ?_⟩
      change P (b - I.starProjection b) = P (a + b)
      rw [map_sub, map_add, (ker _).mpr hi.1, (ker _).mpr ha', sub_zero, zero_add]
    · rintro ⟨v, hv⟩
      refine Submodule.mem_sup.mpr ⟨x - v, (ker _).mp ?_, v, v.property.1, sub_add_cancel _ _⟩
      rw [map_sub, sub_eq_zero]
      exact hv.symm
  constructor
  · intro hs
    have hr : Set.range f = (↑(A ⊔ B : Submodule ℂ E) : Set E) ∩ ↑Aᗮ := by
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        have h : f v ∈ Aᗮ := Aᗮ.starProjection_apply_mem _
        exact ⟨(pre _).mpr ⟨v, (Submodule.starProjection_eq_self_iff.mpr h).symm⟩, h⟩
      · rintro ⟨hx, hx'⟩
        have h := (pre x).mp hx
        rwa [show P x = x from Submodule.starProjection_eq_self_iff.mpr hx'] at h
    obtain ⟨K, hK⟩ := f.antilipschitz_of_injective_of_isClosed_range inj
      (hr.symm ▸ (hs.inter A.isClosed_orthogonal))
    refine ⟨K + 1, by positivity, ?_⟩
    intro v hv hv'
    have h := hK.le_mul_dist ⟨v, hv, hv'⟩ 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))
  · rintro ⟨c, hc, h⟩
    have hh := f.antilipschitz_of_bound (K := ⟨c, hc.le⟩)
      (fun x => h x x.property.1 x.property.2)
    rw [show (↑(A ⊔ B : Submodule ℂ E) : Set E) = P ⁻¹' Set.range f from Set.ext pre]
    exact (hh.isClosed_range f.uniformContinuous).preimage P.continuous
