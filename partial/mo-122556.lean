import OMAStatements.S_mo_122556
import Mathlib
-- ID: mo-122556
-- UTC: 2026-12-23T05:10:43Z
-- SHA: f5dd3d4907e0260332d1310904804adce2b3147e
-- Model: GPT-6
-- Main checkout: 556ce3f1587c4479b37409aea777af3f5c024fa0
-- Missing in general: a global immersion into a regular finite type S-scheme.
-- Two sufficient conditions are an immersive factor or regularity over a coarser base.
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_122556

theorem OMA.partial_1 {S W Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (j : W ⟶ Y) [IsImmersion j] (g : Y ⟶ S) [LocallyOfFiniteType g] [QuasiCompact g]
    (reg : RegularScheme Y) :
    ∃ (T : Scheme) (h : T ⟶ S) (i : W ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = j ≫ g := by
  obtain ⟨T, i, k, hi, hk, eq⟩ :=
    IsImmersion.isImmersion_iff_exists.mp (inferInstance : IsImmersion j)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : AlgebraicGeometry.IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian g }
  have : TopologicalSpace.NoetherianSpace T := k.isOpenEmbedding.isInducing.noetherianSpace
  refine ⟨T, k ≫ g, i, ?_, inferInstance, inferInstance, hi, by rw [← Category.assoc, eq]⟩
  intro x
  have := reg (k x)
  exact IsRegularLocalRing.of_ringEquiv (asIso (k.stalkMap x)).commRingCatIsoToRingEquiv

theorem OMA.partial_2 {S X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (f : X ⟶ S) (g : Y ⟶ S) [IsImmersion f] [LocallyOfFiniteType g] [QuasiCompact g]
    (reg : RegularScheme Y) :
    ∃ (T : Scheme) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  rw [pullback.condition]
  exact OMA.partial_1 (pullback.snd f g) g reg

theorem OMA.partial_3 {S X Y B : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (b : S ⟶ B) [IsSeparated b] [LocallyOfFiniteType f] [QuasiCompact f]
    [LocallyOfFiniteType (g ≫ b)] [QuasiCompact (g ≫ b)]
    (reg : RegularScheme (pullback (f ≫ b) (g ≫ b))) :
    ∃ (T : Scheme) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  refine ⟨_, pullback.fst (f ≫ b) (g ≫ b) ≫ f, pullback.mapDesc f g b,
    reg, inferInstance, inferInstance, inferInstance, ?_⟩
  simp [pullback.mapDesc, pullback.map]
  rw [← Category.assoc, pullback.lift_fst]

#print axioms OMA.partial_1
#print axioms OMA.partial_2
#print axioms OMA.partial_3
