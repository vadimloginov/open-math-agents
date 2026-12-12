import OMAStatements.S_mo_296891
import Mathlib

-- Problem: mo-296891
-- Upstream: https://mathoverflow.net/questions/296891
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_296891

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296891.main) := by
  rintro ⟨k, inst, U, hc, hU⟩
  have h : ((0, 1) : k × k) ∈ weightSubspace k ⊔ U := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp h
  change x.2 = 0 at hx
  have hy2 : y.2 = 1 := by
    have e := congrArg Prod.snd he
    change x.2 + y.2 = 1 at e
    simpa [hx] using e
  have hd := U.sub_mem (hU 1 y hy) hy
  have hw : unipotentAct k 1 y - y ∈ weightSubspace k := by
    change y.2 - y.2 = 0
    exact sub_self _
  have hz := (Submodule.disjoint_def.mp hc.disjoint) _ hw hd
  have e := congrArg Prod.fst hz
  change y.1 + ((1 : ℤ) : k) * y.2 - y.1 = 0 at e
  simp [hy2] at e
