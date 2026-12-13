import OMAStatements.S_mo_454344
import Mathlib

-- Problem: mo-454344
-- Upstream: https://mathoverflow.net/questions/454344
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_454344.main := by
  intro R I X _ _ _ _ _ f
  let g := (LinearMap.fst R X X + LinearMap.snd R X X).prod
    ((LinearMap.range f).mkQ.comp (LinearMap.snd R X X))
  have hs : Function.Surjective g := by
    rintro ⟨x, q⟩
    obtain ⟨y, rfl⟩ := (LinearMap.range f).mkQ_surjective q
    exact ⟨(x - y, y), Prod.ext (sub_add_cancel x y) rfl⟩
  have hk : OMA.S_mo_454344.pushoutRel R I X f = LinearMap.ker g := by
    ext ⟨x, y⟩
    rw [LinearMap.mem_ker]
    change (∃ a, (f a, -f a) = (x, y)) ↔
      (x + y, (LinearMap.range f).mkQ y) = (0, 0)
    rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨add_neg_cancel _, ⟨-a, map_neg f a⟩⟩
    · rintro ⟨h, a, rfl⟩
      exact ⟨-a, by rw [map_neg, neg_neg, eq_neg_of_add_eq_zero_left h]⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hs), ?_⟩
  intro x y
  rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl
