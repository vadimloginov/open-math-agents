import OMAStatements.S_mo_348436
import Mathlib

-- Problem: mo-348436
-- Upstream: https://mathoverflow.net/questions/348436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_348436.main := by
  have inf : Infinite (ℕ → Bool) := by
    refine Infinite.of_injective (fun n : ℕ => fun k : ℕ => decide (n = k)) ?_
    intro a b h
    simpa using congrFun h b
  constructor
  · intro hd
    exact inf.not_finite finite_of_compact_of_discrete
  · intro hp
    let F := fun _ : ℕ => Bool
    let L := isLimitFanMkObjOfIsLimit TopCat.discrete F
      (P := ℕ → Bool) (fun i => ↾fun x => x i) (Types.productLimitCone F).isLimit
    let e := TopCat.homeoOfIso (L.conePointUniqueUpToIso
      (TopCat.piFanIsLimit (fun i => TopCat.discrete.obj (F i))))
    have hc : CompactSpace (TopCat.discrete.obj (ℕ → Bool)) := by
      have : CompactSpace (TopCat.discrete.obj Bool) := by
        have : Finite (TopCat.discrete.obj Bool) := inferInstanceAs (Finite Bool)
        infer_instance
      have : CompactSpace (TopCat.piFan (fun i => TopCat.discrete.obj (F i))).pt :=
        inferInstanceAs (CompactSpace (ℕ → TopCat.discrete.obj Bool))
      apply e.symm.compactSpace
    exact inf.not_finite (finite_of_compact_of_discrete
      (X := TopCat.discrete.obj (ℕ → Bool)))
