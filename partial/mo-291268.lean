import OMAStatements.S_mo_291268
import Mathlib
-- ID: mo-291268
-- UTC: 2026-12-26T09:34:14Z
-- SHA: 3b0aa46e3d183eb2847c2ca14ecf98786ac3a31d
-- Model: GPT-6
-- Still needed: construct one infinite tower with stabilization for every
-- curve defined at any finite stage, and finite generation at finite stages.
open WeierstrassCurve.Affine

open Classical in
theorem OMA.partial_1 {F K : Type} [Field F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (E : WeierstrassCurve.Affine F)
    (h : AddGroup.FG (E⁄K).Point) :
    ∃ L : IntermediateField F K, FiniteDimensional F L ∧
      Function.Surjective (Point.map (W' := E) L.val) := by
  classical
  obtain ⟨s,hs⟩ := AddGroup.fg_def.mp h
  let coords : (E⁄K).Point → Finset K
    | .zero => ∅
    | .some x y _ => {x,y}
  let t := s.biUnion coords
  let L := IntermediateField.adjoin F (↑t : Set K)
  refine ⟨L, IntermediateField.finiteDimensional_adjoin (fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral), ?_⟩
  apply AddMonoidHom.range_eq_top.mp
  rw [eq_top_iff, ← hs, AddSubgroup.closure_le]
  intro P hp
  have sub : ∀ z ∈ coords P, z ∈ L := fun z hz =>
    IntermediateField.subset_adjoin F _ (Finset.mem_biUnion.mpr ⟨P,hp,hz⟩)
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hxy =>
    let a : L := ⟨x,sub x (by simp [coords])⟩
    let b : L := ⟨y,sub y (by simp [coords])⟩
    have hab : (E⁄L).Nonsingular a b :=
      (E.baseChange_nonsingular L.val.injective a b).mp hxy
    exact ⟨Point.some a b hab,rfl⟩
