import OMAStatements.S_mo_431902
import Mathlib

-- Problem: mo-431902
-- Upstream: https://mathoverflow.net/questions/431902
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_431902

theorem OMA.solution : type_of% @OMA.S_mo_431902.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S h r hr
    have vanish (k : Nat) (hk : 2 ≤ k) (hc : RowConcentrated S k (2 * (n : Int)))
        (p q : Int) (x : S.E k p q) :
        S.d k p q x = S.zero k (p + (k : Int)) (q + 1 - (k : Int)) := by
      by_cases e : q = 2 * (n : Int)
      · exact hc _ _ (by omega) _
      · rw [hc p q e x, S.d_zero]
    induction r, hr using Nat.le_induction with
    | base =>
      exact ⟨h, vanish 2 le_rfl h, fun _ _ => ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩⟩
    | succ k hk ih =>
      let step (p q : Int) := S.pageStep k p q (p - k) (q - 1 + k) hk
        (by omega) (by omega) (ih.2.1 _ _) (ih.2.1 _ _)
      have hc : RowConcentrated S (k + 1) (2 * (n : Int)) := by
        intro p q hq x
        let e := step p q
        have eq : e.invFun x = e.invFun (S.zero (k + 1) p q) :=
          (ih.1 p q hq _).trans (ih.1 p q hq _).symm
        exact (e.right_inv x).symm.trans ((congrArg e.toFun eq).trans (e.right_inv _))
      refine ⟨hc, vanish _ (by omega) hc, ?_⟩
      intro p q
      obtain ⟨a⟩ := ih.2.2 p q
      let b := step p q
      refine ⟨⟨fun x => b.toFun (a.toFun x), fun y => a.invFun (b.invFun y), ?_, ?_⟩⟩
      · intro x
        exact (congrArg a.invFun (b.left_inv _)).trans (a.left_inv x)
      · intro y
        exact (congrArg b.toFun (a.right_inv _)).trans (b.right_inv y)
  · intro n D p
    constructor
    · intro c
      apply D.pairB_inj
      intro β
      rw [← D.adj_s, ← D.adj_f, D.fShriek_sStar]
    · intro γ
      apply D.pairE_inj
      intro α
      rw [← D.adj_f, ← D.adj_s, D.sStar_fShriek]
  · intro n hn
    have h : 2 * (n : Int) ≠ 0 := by omega
    have e : BMCn n (2 * (n : Int)) = Int := if_pos rfl
    have f : BMPoint (2 * (n : Int)) = Unit := if_neg h
    have z : BMPoint 0 = Int := if_pos rfl
    rw [e, f, z]
    exact ⟨fun g => ⟨0, 1, by decide, Subsingleton.elim _ _⟩,
      ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩⟩
