import OMAStatements.S_mo_452799
import Mathlib

-- Problem: mo-452799
-- Upstream: https://mathoverflow.net/questions/452799
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_452799
open OMA.S_mo_452799

def s1 : Configuration :=
  [(0, [(0, 2), (1, 1), (2, 1), (3, 1)]),
   (1, [(0, 21), (1, 0), (2, 0), (3, 0)]),
   (2, [(1, 21), (2, 21), (3, 21), (4, 0)]),
   (21, [(1, 2), (2, 2), (3, 2), (4, 1)])]

def s2 : Configuration :=
  [(1, [(0, 21), (1, 19), (2, 13), (3, 20)]),
   (21, [(1, 19), (2, 13), (3, 20), (4, 1)]),
   (19, [(0, 21), (2, 13), (3, 20), (4, 1)]),
   (13, [(0, 21), (1, 19), (3, 20), (4, 1)]),
   (20, [(0, 21), (1, 19), (2, 13), (4, 1)])]

def s3 : Configuration :=
  [(11, [(0, 13), (1, 16), (3, 17), (4, 13)]),
   (13, [(0, 11), (1, 19), (3, 20), (4, 11)]),
   (16, [(0, 19), (2, 11), (3, 17), (4, 19)]),
   (17, [(0, 20), (1, 16), (2, 11), (4, 20)]),
   (19, [(0, 16), (2, 13), (3, 20), (4, 16)]),
   (20, [(0, 17), (1, 19), (2, 13), (4, 17)])]

def s4 : Configuration :=
  [(8, [(0, 15), (1, 13), (3, 13), (4, 18)]),
   (11, [(0, 13), (1, 16), (3, 17), (4, 13)]),
   (13, [(0, 11), (1, 8), (3, 8), (4, 11)]),
   (15, [(1, 16), (2, 8), (3, 17), (4, 18)]),
   (16, [(0, 15), (2, 11), (3, 17), (4, 18)]),
   (17, [(0, 15), (1, 16), (2, 11), (4, 18)]),
   (18, [(0, 15), (1, 16), (2, 8), (3, 17)])]

def s5 : Configuration :=
  [(5, [(0, 14), (1, 11), (3, 11), (4, 8)]),
   (8, [(0, 15), (1, 13), (3, 13), (4, 5)]),
   (11, [(0, 13), (1, 5), (3, 5), (4, 13)]),
   (13, [(0, 11), (1, 8), (3, 8), (4, 11)]),
   (14, [(1, 15), (2, 5), (3, 15), (4, 15)]),
   (15, [(1, 14), (2, 8), (3, 14), (4, 14)])]

theorem step0 : Move initial s1 := by
  apply Move.insert (a := 1) (b := 2) (c := 3) (x := 4) (i := 0) (j := 1) (k := 2) (l := 21)
  decide +kernel

theorem step1 : Move s1 s2 := by
  apply Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4) (i := 0) (j := 2) (k := 20) (l := 13) (m := 19)
  decide +kernel

theorem step2 : Move s2 s3 := by
  apply Move.flip (a := 2) (b := 1) (c := 3) (d := 4) (e := 0) (i := 21) (j := 1) (k := 17) (l := 16) (m := 11)
  decide +kernel

theorem step3 : Move s3 s4 := by
  apply Move.flip (a := 2) (b := 0) (c := 4) (d := 3) (e := 1) (i := 19) (j := 20) (k := 18) (l := 15) (m := 8)
  decide +kernel

theorem step4 : Move s4 s5 := by
  apply Move.unflip (a := 1) (b := 3) (c := 4) (d := 0) (e := 2) (i := 5) (j := 14) (k := 18) (l := 17) (m := 16)
  decide +kernel

theorem step5 : Move s5 target := by
  apply Move.remove (a := 1) (b := 3) (c := 4) (x := 2) (i := 5) (j := 8) (k := 14) (l := 15)
  decide +kernel

end OMA.Aux_mo_452799

open OMA.Aux_mo_452799

theorem OMA.solution : type_of% @OMA.S_mo_452799.main := by
  exact ((((((Relation.ReflTransGen.refl).tail step0).tail step1).tail step2).tail step3).tail step4).tail step5
