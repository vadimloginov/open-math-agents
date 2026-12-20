import OMAStatements.S_mo_219080
import Mathlib

-- Problem: mo-219080
-- Upstream: https://mathoverflow.net/questions/219080
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_219080.main := by
  intro E _ _ M p ball H ext pair hM _ basis chart comp natural detect U hU hp
  obtain ⟨B, bB, oB, pB, BU⟩ := basis U hU hp
  obtain ⟨D, oD, pD, DB, ⟨e⟩⟩ := chart B oB pB
  obtain ⟨A, bA, oA, pA, AD⟩ := basis D oD pD
  have AB := AD.trans DB
  let S := B \ M
  let T : Set E := {x | ∃ a ∈ A \ M, JoinedIn S a x}
  let O := A ∪ T
  have oT : IsOpen T := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨a, ha, hax⟩
    exact ⟨pathComponentIn S a, fun y hy => ⟨a, ha, hy⟩,
      (oB.sdiff hM).pathComponentIn a, hax⟩
  have liftJoin : ∀ a ∈ A \ M, ∀ x, JoinedIn S a x → JoinedIn (O \ M) a x := by
    intro a ha x h
    apply (show JoinedIn (pathComponentIn S a) a x from
      (isPathConnected_pathComponentIn h.source_mem).joinedIn _ (JoinedIn.refl h.source_mem) _ h).mono
    intro y hy
    exact ⟨Or.inr ⟨a, ha, hy⟩, (pathComponentIn_subset hy).2⟩
  have rep : ∀ x ∈ O \ M, ∃ a ∈ A \ M, JoinedIn (O \ M) a x := by
    rintro x ⟨hx, hm⟩
    rcases hx with hx | ⟨a, ha, h⟩
    · exact ⟨x, ⟨hx, hm⟩, JoinedIn.refl ⟨Or.inl hx, hm⟩⟩
    · exact ⟨a, ha, liftJoin a ha x h⟩
  refine ⟨O, oA.union oT, Or.inl pA, ?_, ?_⟩
  · rintro x (hx | ⟨a, _, h⟩)
    · exact BU (AB hx)
    · exact BU h.target_mem.1
  intro x hx y hy z hz
  obtain ⟨a, ha, ax⟩ := rep x hx
  obtain ⟨b, hb, by'⟩ := rep y hy
  obtain ⟨c, hc, cz⟩ := rep z hz
  let f := fun t => e (ext AD (pair A a t))
  have eqJoin : ∀ u ∈ A \ M, ∀ v ∈ A \ M, f u = f v → JoinedIn (O \ M) u v := by
    intro u hu v hv he
    apply liftJoin u hu v
    apply (detect B bB a u v ⟨AB ha.1, ha.2⟩ ⟨AB hu.1, hu.2⟩ ⟨AB hv.1, hv.2⟩).mp
    rw [← natural bA bB (AD.trans DB) a u ha hu,
      ← natural bA bB (AD.trans DB) a v ha hv, comp AD DB, comp AD DB]
    exact congrArg (ext DB) (e.injective he)
  have pigeon : f a = f b ∨ f a = f c ∨ f b = f c := by
    cases f a <;> cases f b <;> cases f c <;> simp
  rcases pigeon with h | h | h
  · exact Or.inl (ax.symm.trans ((eqJoin a ha b hb h).trans by'))
  · exact Or.inr (Or.inl (ax.symm.trans ((eqJoin a ha c hc h).trans cz)))
  · exact Or.inr (Or.inr (by'.symm.trans ((eqJoin b hb c hc h).trans cz)))
