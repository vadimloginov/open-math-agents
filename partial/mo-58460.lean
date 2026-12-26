import OMAStatements.S_mo_58460
import Mathlib
-- ID: mo-58460
-- UTC: 2026-12-26T14:03:58Z
-- SHA: 9af837fe45428584006e51719a24d6ce5fa8f8e9
-- Model: unknown
-- A homotopy retraction suffices even if the homotopy moves the basepoint.
-- Missing: construct the closed smooth Riemannian aspherical manifold
-- with the given complex as a homotopy retract.

open CategoryTheory FundamentalGroupoidFunctor

theorem OMA.partial_1 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : ContinuousMap X Y) (r : ContinuousMap Y X)
    (h : ContinuousMap.Homotopic (r.comp i) (ContinuousMap.id X)) (x : X) :
    Function.Injective (FundamentalGroup.map i x) := by
  have e : FundamentalGroupoid.map i ⋙ FundamentalGroupoid.map r ≅
      𝟭 (FundamentalGroupoid X) := by
    simpa only [FundamentalGroupoid.map_id, FundamentalGroupoid.map_comp]
      using asIso (homotopicMapsNatIso h.some)
  let : (FundamentalGroupoid.map i).Faithful := e.faithful_of_comp
  exact (FundamentalGroupoid.map i).map_injective
    (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk x)
