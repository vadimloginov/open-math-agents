import OMAStatements.S_mo_475717
import Mathlib
-- ID: mo-475717
-- UTC: 2026-12-25T20:56:38Z
-- SHA: e819aa99d925a7e2eea6e5be6c2ae9a2e0a99630
-- Model: GPT-6

open OMA.S_mo_475717 Filter Topology

-- In dimension one, acyclicity excludes every nonzero anticanonical
-- section. Ampleness in the question only gives sections of some power,
-- and the higher-dimensional existence problem remains open here.
theorem OMA.partial_1 {X : Type} [TopologicalSpace X] {A : Atlas 1 X}
    (ha : ComplexAtlas A) (ht : TangentAcyclic A)
    {s : LocalFunctions 1 X} (hs : AnticanonicalSection A 1 s) : s = 0 := by
  let v : X → Coord 1 := fun y _ => s y (A y y)
  have transport (i y : X) (hy : y ∈ (A i).source) :
      fderiv ℂ (fun u => A i ((A y).symm u)) (A y y) (v y) =
        fun _ => s i (A i y) := by
    let L := fderiv ℂ (fun u => A i ((A y).symm u)) (A y y)
    have hv : v y = s y (A y y) • (Pi.single (0 : Fin 1) (1 : ℂ)) := by
      ext k
      fin_cases k
      simp [v]
    funext k
    fin_cases k
    rw [hv, map_smul, hs.2.2 y i y (ha.1 y) hy]
    simp only [pow_one, ← LinearMap.det_toMatrix', Matrix.det_fin_one,
      LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, Pi.smul_apply, smul_eq_mul]
    rfl
  have h : VectorFieldOn A Set.univ v := by
    intro i x _ hx
    have hz := (A i).map_source hx
    apply (show DifferentiableAt ℂ (fun z => fun _ : Fin 1 => s i z) (A i x) from
      differentiableAt_pi.mpr fun _ => (hs.1 i).differentiableAt
        ((A i).open_target.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [(A i).open_target.mem_nhds hz] with z hzt
    exact (transport i _ ((A i).map_target hzt)).trans (by rw [(A i).right_inv hzt])
  funext i z
  by_cases hz : z ∈ (A i).target
  · have e := transport i _ ((A i).map_target hz)
    rw [ht.1 v h, map_zero, (A i).right_inv hz] at e
    exact congrFun e.symm 0
  · exact hs.2.1 i z hz

#print axioms OMA.partial_1
