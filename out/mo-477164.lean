import OMAStatements.S_mo_477164
import Mathlib
-- mo-477164
-- UTC: 2026-12-22T19:15:57Z
-- Source: eb18ec3c9dcff7c3d241946fece8a6a9960be658
-- Model: unknown

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Preadditive OMA.S_mo_477164

theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  constructor
  · intro T _ _ _ B C f
    constructor
    · rintro ⟨D, e, he⟩
      refine ⟨e.hom ≫ biprod.fst, D, biprod.inr ≫ e.inv, e.hom ≫ biprod.snd,
        by rw [← Category.assoc, he]; simp, by simp, ?_⟩
      apply (cancel_mono e.hom).mp
      rw [sub_comp]
      simp only [Category.assoc, e.inv_hom_id, Category.comp_id, he, Category.id_comp]
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm, ← comp_add, biprod.total, Category.comp_id]
    · rintro ⟨r, D, i, p, hr, hi, h⟩
      have fp : f ≫ p = 0 := by
        have a := congrArg (fun z : C ⟶ C => f ≫ z) h
        rw [← Category.assoc, comp_sub, Category.comp_id, ← Category.assoc, hr,
          Category.id_comp, sub_self] at a
        simpa [hi] using congrArg (fun z : B ⟶ C => z ≫ p) a
      have ir : i ≫ r = 0 := by
        have a := congrArg (fun z : C ⟶ C => z ≫ r) h
        rw [sub_comp, Category.id_comp, Category.assoc, Category.assoc, hr,
          Category.comp_id, sub_self] at a
        have b := congrArg (fun z : C ⟶ B => i ≫ z) a
        rwa [← Category.assoc, hi, Category.id_comp, comp_zero] at b
      refine ⟨D, ⟨biprod.lift r p, biprod.desc f i, ?_, ?_⟩, ?_⟩
      · rw [biprod.lift_desc, h, add_comm, sub_add_cancel]
      · ext <;> simp [hr, hi, fp, ir]
      · change f ≫ biprod.lift r p = _
        ext <;> simp [hr, fp]
  · intro T _ _ _ _ _ _ t ht
    have split : t.mor₃ = 0 → IsSummandInclusion t.mor₁ := by
      intro hz
      obtain ⟨e, he, _⟩ := exists_iso_binaryBiproduct_of_distTriang t ht hz
      exact ⟨t.obj₃, e, he⟩
    refine ⟨⟨?_, split⟩, ?_⟩
    · rintro ⟨D, e, he⟩
      apply t.mor₃_eq_zero_of_mono₁ ht
      have : Mono (t.mor₁ ≫ e.hom) := by rw [he]; infer_instance
      exact mono_of_mono t.mor₁ e.hom
    · intro n r hr hn
      apply split
      apply t.mor₃_eq_zero_of_mono₁ ht
      have : Mono (t.mor₁ ≫ r) := by rw [hr]; infer_instance
      exact mono_of_mono t.mor₁ r
