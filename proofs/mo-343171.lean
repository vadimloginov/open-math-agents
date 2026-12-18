import OMAStatements.S_mo_343171
import Mathlib

-- Problem: mo-343171
-- Upstream: https://mathoverflow.net/questions/343171
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_343171.main := by
  intro S
  have cut_eq : ∀ {X Y U : OMA.S_mo_343171.Variety S}, OMA.S_mo_343171.Cut X Y U →
      OMA.S_mo_343171.cls X = OMA.S_mo_343171.cls Y + OMA.S_mo_343171.cls U := by
    intro X Y U h
    have hm : FreeAbelianGroup.of X - FreeAbelianGroup.of Y - FreeAbelianGroup.of U ∈
        OMA.S_mo_343171.relations S :=
      AddSubgroup.subset_closure (Or.inr ⟨X, Y, U, h, rfl⟩)
    have : OMA.S_mo_343171.cls X - OMA.S_mo_343171.cls Y - OMA.S_mo_343171.cls U = 0 := by
      unfold OMA.S_mo_343171.cls
      rw [← map_sub, ← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).2 hm
    rw [← sub_eq_zero, ← this]; abel
  have same_eq : ∀ {X Y : OMA.S_mo_343171.Variety S}, OMA.S_mo_343171.Same X Y →
      OMA.S_mo_343171.cls X = OMA.S_mo_343171.cls Y := by
    intro X Y h
    have hm : FreeAbelianGroup.of X - FreeAbelianGroup.of Y ∈ OMA.S_mo_343171.relations S :=
      AddSubgroup.subset_closure (Or.inl ⟨X, Y, h, rfl⟩)
    have : OMA.S_mo_343171.cls X - OMA.S_mo_343171.cls Y = 0 := by
      unfold OMA.S_mo_343171.cls
      rw [← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).2 hm
    exact sub_eq_zero.1 this
  refine ⟨fun X Y Z U V h1 h2 h3 => ?_, fun A _ μ hs hc => ?_⟩
  · have a := cut_eq h1
    have b := cut_eq h2
    have c := same_eq h3
    rw [a, c] at b
    exact add_right_cancel b
  · let g : FreeAbelianGroup (OMA.S_mo_343171.Variety S) →+ A := FreeAbelianGroup.lift μ
    have hle : OMA.S_mo_343171.relations S ≤ g.ker := by
      apply (AddSubgroup.closure_le _).2
      rintro r (⟨X, Y, h, rfl⟩ | ⟨X, Y, U, h, rfl⟩)
      · simp [g, AddMonoidHom.mem_ker, hs X Y h]
      · simp [g, AddMonoidHom.mem_ker, hc X Y U h]
    refine ⟨QuotientAddGroup.lift _ g hle, fun X => ?_⟩
    simp [OMA.S_mo_343171.cls, g]
