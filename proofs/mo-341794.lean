import OMAStatements.S_mo_341794
import Mathlib

-- Problem: mo-341794
-- Upstream: https://mathoverflow.net/questions/341794
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_341794
open scoped ComplexConjugate

namespace OMA.Aux_mo_341794

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def mirror (B : ComplexAtlas Y) : ComplexAtlas Y where
  charts := mirrorCharts B.charts
  covers y := by
    obtain ⟨e, he, hy⟩ := B.covers y
    exact ⟨mirrorChart e, ⟨e, he, rfl⟩, hy⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩ z hz
    have H := (B.compatible e he d hd (conj z) hz).conj_conj
    rw [starRingEnd_self_apply] at H
    exact H

lemma twice (B : ComplexAtlas Y) : B.charts = mirrorCharts (mirror B).charts := by
  change B.charts = mirrorChart '' (mirrorChart '' B.charts)
  have h : (fun e : Chart Y => mirrorChart (mirrorChart e)) = @id (Chart Y) := by
    funext e
    apply OpenPartialHomeomorph.ext
    · intro x
      exact starRingEnd_self_apply (e x)
    · intro z
      exact congrArg e.symm (starRingEnd_self_apply z)
    · rfl
  rw [Set.image_image, h, Set.image_id]

noncomputable def move (f : X ≃ₜ Y) (e : Chart X) : Chart Y :=
  (e.symm.transHomeomorph f).symm

lemma compatible_move (A : ComplexAtlas X) (f : X ≃ₜ Y)
    (e : Chart X) (he : e ∈ A.charts) (d : Chart X) (hd : d ∈ A.charts)
    (z : ℂ) (hz : z ∈ domain (move f e) (move f d) id) :
    DifferentiableAt ℂ (coord (move f e) (move f d) id) z := by
    change z ∈ e.target ∩ (fun w => f.symm (f (e.symm w))) ⁻¹' d.source at hz
    change DifferentiableAt ℂ (fun w => d (f.symm (f (e.symm w)))) z
    simp only [Homeomorph.symm_apply_apply] at hz ⊢
    exact A.compatible e he d hd z hz

noncomputable def transport (A : ComplexAtlas X) (f : X ≃ₜ Y) : ComplexAtlas Y where
  charts := move f '' A.charts
  covers y := by
    obtain ⟨e, he, hy⟩ := A.covers (f.symm y)
    exact ⟨move f e, ⟨e, he, rfl⟩, hy⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩ z hz
    exact compatible_move A f e he d hd z hz

end OMA.Aux_mo_341794

open OMA.Aux_mo_341794

theorem OMA.solution : type_of% @OMA.S_mo_341794.main := by
  intro S T _ _ _ _ _ _ _ _ A B f hf
  obtain ⟨m, hm⟩ := hf
  refine ⟨mirror B, transport A f, m, twice B, ?_, f, Homeomorph.refl T,
    ⟨?_, ?_⟩, ⟨B.compatible, B.compatible⟩, ?_⟩
  · rintro e he _ ⟨d, hd, rfl⟩
    exact hm e he d hd
  · rintro e he _ ⟨d, hd, rfl⟩ z hz
    exact compatible_move A f e he d hd z hz
  · rintro _ ⟨e, he, rfl⟩ d hd z hz
    exact compatible_move A f e he d hd z hz
  · suffices (⟨(f.symm.trans f).trans (Homeomorph.refl T),
        ((f.symm.trans f).trans (Homeomorph.refl T)).continuous⟩ : C(T, T)) =
        ContinuousMap.id T by
      rw [this]
    ext x
    exact f.apply_symm_apply x
