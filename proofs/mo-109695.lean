import OMAStatements.S_mo_109695
import Mathlib

-- Problem: mo-109695
-- Upstream: https://mathoverflow.net/questions/109695
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_109695 Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_109695.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β h f hf hb x
    exact hf (hb.trans h) _
  · intro α _
    refine ⟨⟨fun _ => false, fun _ _ => rfl⟩, lt_of_le_of_lt ?_ (lt_succ aleph0)⟩
    by_cases h : α < omega0
    · refine (mk_subtype_le _).trans (le_of_lt ?_)
      rw [mk_arrow, mk_bool, Cardinal.mk_Iio_ordinal]
      simp only [Cardinal.lift_ofNat, Cardinal.lift_lift]
      apply power_lt_aleph0
      · exact_mod_cast (natCast_lt_aleph0 (n := 2))
      · simpa only [lift_lt_aleph0] using card_lt_aleph0.mpr h
    · apply le_trans _ one_lt_aleph0.le
      apply mk_le_one_iff_set_subsingleton.mpr
      intro f hf g hg
      funext x
      exact (hf (le_of_not_gt h) x).trans (hg (le_of_not_gt h) x).symm
  · let e : (Set.Iio omega0.{0} → Bool) ≃ InvLimitAtOmega :=
      { toFun := fun f =>
          ⟨fun b => ⟨fun x => f ⟨x.val, lt_trans (show x.val < b.val from x.property) b.property⟩,
            fun h => False.elim (not_le_of_gt b.property h)⟩, fun _ _ _ _ => rfl⟩
        invFun := fun s x =>
          (s.val ⟨succ x.val, isSuccLimit_omega0.succ_lt x.property⟩).val
            ⟨x.val, lt_succ x.val⟩
        left_inv := fun _ => rfl
        right_inv := by
          intro s
          apply Subtype.ext
          funext b
          apply Subtype.ext
          funext x
          exact (s.property ⟨succ x.val, isSuccLimit_omega0.succ_lt
            (lt_trans (show x.val < b.val from x.property) b.property)⟩ b (succ_le_of_lt x.property)
            ⟨x.val, lt_succ x.val⟩).symm }
    have hc : Cardinal.mk InvLimitAtOmega = 2 ^ aleph0.{1} := by
      rw [← Cardinal.mk_congr e, mk_arrow, mk_bool, Cardinal.mk_Iio_ordinal, card_omega0]
      simp
    exact ⟨hc, hc.symm ▸ succ_le_of_lt (Cardinal.cantor aleph0.{1})⟩
