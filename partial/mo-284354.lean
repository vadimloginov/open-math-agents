import OMAStatements.S_mo_284354
import Mathlib.GroupTheory.FiniteAbelian.Basic

-- ID: mo-284354
-- UTC: 2026-12-22T17:21:18Z
-- SHA: a164d737e1dcd08757bb35411684784c54f0b1a7
-- Model: GPT-6
-- It remains to prove finite generation in degree two for the arithmetic schemes in the question.
open AlgebraicGeometry CategoryTheory OMA.S_mo_284354
universe u

theorem OMA.partial_1 (X : Scheme.{u}) (n i : ℕ) (x : (((constantSheaf X.smallEtaleTopology Ab.{u}).obj (AddCommGrpCat.of (ULift.{u} (ZMod n)))).H i)) :
    n • x = 0 := by
  let A := AddCommGrpCat.of (ULift.{u} (ZMod n))
  let T := constantSheaf X.smallEtaleTopology Ab.{u} ⋙
    Sheaf.functorH.{u} X.smallEtaleTopology i
  have h : n • 𝟙 A = 0 := by
    ext a
    change n • a.down = (0 : ZMod n)
    exact ZModModule.char_nsmul_eq_zero n _
  have e : T.map (n • 𝟙 A) = T.map (0 : A ⟶ A) := congrArg (fun f : A ⟶ A => T.map f) h
  rw [T.map_nsmul, T.map_id, T.map_zero] at e
  exact congrArg (fun f : T.obj A ⟶ T.obj A => f.hom x) e

theorem OMA.partial_2 (X : Scheme.{u}) (n i : ℕ) (hn : 0 < n)
    [AddGroup.FG ((((constantSheaf X.smallEtaleTopology Ab.{u}).obj (AddCommGrpCat.of (ULift.{u} (ZMod n)))).H i))] : Finite ((((constantSheaf X.smallEtaleTopology Ab.{u}).obj (AddCommGrpCat.of (ULift.{u} (ZMod n)))).H i)) := by
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro x
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, OMA.partial_1 X n i x⟩
