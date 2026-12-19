import OMAStatements.S_mo_334783
import Mathlib

-- Problem: mo-334783
-- Upstream: https://mathoverflow.net/questions/334783
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem OMA.fiberMap_fac {X Y T : Scheme} (b : Y ⟶ X) (p : X ⟶ T) (t : T) :
    OMA.S_mo_334783.fiberMap b p t ≫ p.fiberι t = (b ≫ p).fiberι t ≫ b :=
  pullback.lift_fst _ _ _

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem OMA.fiberMap_snd {X Y T : Scheme} (b : Y ⟶ X) (p : X ⟶ T) (t : T) :
    OMA.S_mo_334783.fiberMap b p t ≫ p.fiberToSpecResidueField t =
      (b ≫ p).fiberToSpecResidueField t :=
  pullback.lift_snd _ _ _

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_334783.main := by
  intro T s _ n I _ _ Y b hb p
  have key : ∀ t : T, (I.comap (p.fiberι t)).comap (OMA.S_mo_334783.fiberMap b p t) =
      (I.comap b).comap ((b ≫ p).fiberι t) := by
    intro t
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      OMA.fiberMap_fac]
  constructor
  · intro h t
    refine ⟨by rw [key]; exact h t, ?_⟩
    intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨l, hl, hu⟩ := hb.2 W (g ≫ p.fiberι t) hg
    have hl' : l ≫ b = g ≫ p.fiberι t := hl
    have w : l ≫ (b ≫ p) = (g ≫ p.fiberToSpecResidueField t) ≫ T.fromSpecResidueField t := by
      rw [← Category.assoc, hl', Category.assoc, Category.assoc, Scheme.Hom.fiber_fac]
    obtain ⟨k, hk1, hk2⟩ : ∃ k : W ⟶ (b ≫ p).fiber t, k ≫ (b ≫ p).fiberι t = l ∧
        k ≫ (b ≫ p).fiberToSpecResidueField t = g ≫ p.fiberToSpecResidueField t :=
      ⟨pullback.lift l (g ≫ p.fiberToSpecResidueField t) w,
        pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    refine ⟨k, ?_, ?_⟩
    · apply pullback.hom_ext
      · change (k ≫ OMA.S_mo_334783.fiberMap b p t) ≫ p.fiberι t = g ≫ p.fiberι t
        rw [Category.assoc, OMA.fiberMap_fac, ← hl', ← Category.assoc, hk1]
      · change (k ≫ OMA.S_mo_334783.fiberMap b p t) ≫ p.fiberToSpecResidueField t =
          g ≫ p.fiberToSpecResidueField t
        rw [Category.assoc, OMA.fiberMap_snd, hk2]
    · intro m hm
      have hm' : m ≫ OMA.S_mo_334783.fiberMap b p t = g := hm
      apply pullback.hom_ext
      · refine Eq.trans ?_ hk1.symm
        apply hu
        change (m ≫ (b ≫ p).fiberι t) ≫ b = g ≫ p.fiberι t
        rw [Category.assoc, ← OMA.fiberMap_fac, ← Category.assoc, hm']
      · refine Eq.trans ?_ hk2.symm
        change m ≫ (b ≫ p).fiberToSpecResidueField t = g ≫ p.fiberToSpecResidueField t
        rw [← OMA.fiberMap_snd, ← Category.assoc, hm']
  · intro h t
    rw [← key]
    exact (h t).1
