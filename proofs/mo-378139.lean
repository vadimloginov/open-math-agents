import OMAStatements.S_mo_378139
import Mathlib

-- Problem: mo-378139
-- Upstream: https://mathoverflow.net/questions/378139
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_378139.main := by
  intro A hinf hfin
  have pick (n : ℕ) : ∃ x ∈ A n, ∀ i < n, x ∉ A i := by
    have hf : (⋃ i : Fin n, A n ∩ A i.val).Finite :=
      Set.finite_iUnion fun i => hfin n i.val (ne_of_gt i.isLt)
    obtain ⟨x, hx, hout⟩ := ((hinf n).sdiff hf).nonempty
    exact ⟨x, hx, fun i hi hi' =>
      hout (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx, hi'⟩)⟩
  choose f hf avoid using pick
  refine ⟨(Set.range f)ᶜ, ?_, fun n h => h (hf n) ⟨n, rfl⟩⟩
  intro n
  apply ((hinf n).sdiff ((Set.finite_Iic n).image f)).mono
  rintro x ⟨hx, hout⟩
  refine ⟨hx, ?_⟩
  rintro ⟨i, rfl⟩
  exact avoid i n (lt_of_not_ge fun h => hout ⟨i, h, rfl⟩) hx
