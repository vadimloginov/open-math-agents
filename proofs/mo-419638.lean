import OMAStatements.S_mo_419638
import Mathlib

-- Problem: mo-419638
-- Upstream: https://mathoverflow.net/questions/419638
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


universe w

namespace OMA.Aux_mo_419638
open Cardinal

theorem mk_zfset_le : #ZFSet.{w} ≤ univ.{w, w + 1} := by
  have hinj : Function.Injective
      (fun x : ZFSet.{w} => (⟨Order.succ (ZFSet.rank x), ⟨x, ZFSet.mem_vonNeumann_succ x⟩⟩ :
        Σ o : Ordinal.{w}, (ZFSet.vonNeumann o))) := by
    intro x y h
    exact congrArg (fun p : (Σ o : Ordinal.{w}, (ZFSet.vonNeumann o)) => (p.2 : ZFSet.{w})) h
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
  rw [Cardinal.mk_ordinal]
  have hb : (⨆ o : Ordinal.{w}, #(ZFSet.vonNeumann o)) ≤ univ.{w, w + 1} := by
    refine ciSup_le' fun o => ?_
    rw [ZFSet.cardinalMk_coe_sort]
    exact (Cardinal.lift_lt_univ' _).le
  calc univ.{w, w + 1} * (⨆ o : Ordinal.{w}, #(ZFSet.vonNeumann o))
      ≤ univ.{w, w + 1} * univ.{w, w + 1} := by gcongr
    _ = univ.{w, w + 1} := Cardinal.mul_eq_self Cardinal.aleph0_lt_univ.le

end OMA.Aux_mo_419638

theorem OMA.solution : type_of% @OMA.S_mo_419638.main.{w} := by
  intro W V hW h
  have h1 : Cardinal.univ.{w, w + 1} ≤ Cardinal.mk W := by
    have := mt Cardinal.small_iff_lift_mk_lt_univ.{w + 1, w}.2 hW
    rw [not_lt, Cardinal.lift_id] at this
    exact this
  have h2 : Cardinal.mk V ≤ Cardinal.univ.{w, w + 1} :=
    (Cardinal.mk_set_le V).trans OMA.Aux_mo_419638.mk_zfset_le
  exact absurd (h.trans_le (h2.trans h1)) (lt_irrefl _)
