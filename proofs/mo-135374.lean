import OMAStatements.S_mo_135374
import Mathlib

-- Problem: mo-135374
-- Upstream: https://mathoverflow.net/questions/135374
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_135374

theorem OMA.solution : type_of% @OMA.S_mo_135374.main := by
  constructor
  · intro g
    have hz : boundaryMap (orientableWord g) = 0 := by
      apply AddMonoidHom.ext
      intro f
      simp only [boundaryMap, orientableWord, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        AddMonoidHom.zero_apply]
      induction List.finRange g with
      | nil => simp
      | cons k ks ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
          List.sum_cons, if_true, Bool.false_eq_true, if_false, ih]
        rw [add_zero, add_left_comm (f ⟨2 * k.val + 1, by omega⟩), add_neg_cancel, add_zero, add_neg_cancel]
    refine ⟨hz, ?_⟩
    rw [hz, AddMonoidHom.ker_zero, AddMonoidHom.range_zero]
    exact ⟨⟨AddSubgroup.topEquiv⟩, ⟨QuotientAddGroup.quotientBot⟩⟩
  intro m
  have hd (f : Fin (m + 1) → ℤ) :
      boundaryMap (nonOrientableWord m) f = 2 * ∑ k, f k := by
    rw [← List.toFinset_finRange (m + 1), List.sum_toFinset f (List.nodup_finRange _)]
    simp only [boundaryMap, nonOrientableWord, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    induction List.finRange (m + 1) with
    | nil => simp
    | cons k ks ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.sum_cons, if_true, ih]
      omega
  refine ⟨hd, ?_, ?_⟩
  · refine ⟨{
      toFun := fun f i => f.val i.succ
      invFun := fun p => ⟨Fin.cons (α := fun _ => ℤ) (-(∑ i, p i)) p, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := by intros; rfl }⟩
    · rw [AddMonoidHom.mem_ker, hd, Fin.sum_univ_succ]
      simp
    · intro f
      have h := f.property
      rw [AddMonoidHom.mem_ker, hd, Fin.sum_univ_succ] at h
      apply Subtype.ext
      funext i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; omega
      | succ j => simp
    · intro p
      funext i
      simp
  · let φ : ℤ →+ ZMod 2 := (Int.castRingHom (ZMod 2)).toAddMonoidHom
    have hr : (boundaryMap (nonOrientableWord m)).range = φ.ker := by
      ext z
      rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
      change _ ↔ (z : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨f, rfl⟩
        rw [hd]
        exact ⟨∑ i, f i, by simp⟩
      · rintro ⟨k, rfl⟩
        refine ⟨Fin.cons (α := fun _ => ℤ) k (fun _ => 0), ?_⟩
        rw [hd, Fin.sum_univ_succ]
        simp
    rw [hr]
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective φ ZMod.intCast_surjective⟩
