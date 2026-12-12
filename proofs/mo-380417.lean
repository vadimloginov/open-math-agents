import OMAStatements.S_mo_380417
import Mathlib

-- Problem: mo-380417
-- Upstream: https://mathoverflow.net/questions/380417
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_380417.main := by
  intro G _ H h C N
  have hc : H ≤ C := fun a ha =>
    Subgroup.mem_centralizer_iff.mpr fun b hb => h b hb a ha
  have hn : C ≤ N := Subgroup.centralizer_le_normalizer _
  have nc : (H.subgroupOf C).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hc).mpr hn
  have nn : (H.subgroupOf N).Normal := H.normal_in_normalizer
  refine ⟨hc, hn, nc, nn, nc, nn,
    QuotientGroup.map (H.subgroupOf C) (H.subgroupOf N)
      (Subgroup.inclusion hn) (fun _ hx => hx), ?_⟩
  intro x y
  induction x using QuotientGroup.induction_on with
  | _ a =>
    induction y using QuotientGroup.induction_on with
    | _ b =>
      erw [QuotientGroup.map_mk, QuotientGroup.map_mk, QuotientGroup.eq, QuotientGroup.eq]
      exact fun hab => hab
