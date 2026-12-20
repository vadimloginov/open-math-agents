import OMAStatements.S_mo_191073
import Mathlib

-- Problem: mo-191073
-- Upstream: https://mathoverflow.net/questions/191073
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_191073 in
theorem OMA.solution : type_of% @OMA.S_mo_191073.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [modelE, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
    · simp [WeierstrassCurve.Projective.Equation, WeierstrassCurve.Projective.polynomial,
        modelE, ptP]
    · simp [WeierstrassCurve.Projective.Equation, WeierstrassCurve.Projective.polynomial,
        modelE, ptQ]; norm_num
    · ext i; fin_cases i <;> simp [WeierstrassCurve.Projective.neg,
        WeierstrassCurve.Projective.negY, modelE, ptP]
    · ext i; fin_cases i <;> simp [WeierstrassCurve.Projective.neg,
        WeierstrassCurve.Projective.negY, modelE, ptQ] <;> norm_num
  · intro K _
    refine ⟨fun c h => ?_, fun h2 c h => ?_⟩
    · have := congrFun h 2; simp [ptP, neutral] at this
    · have := congrFun h 0; simp [ptQ, neutral] at this; exact h2 this
  · refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> decide
    · simp [modelE, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; decide
  · intro A _ P Q
    refine ⟨fun x y => ?_, fun hP => ?_⟩
    · simp only [sameClass, Prod.ext_iff, Prod.fst_add, Prod.snd_add, zero_add]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, h'.symm⟩
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl ⟨h, trivial⟩
        · exact Or.inr ⟨h, h'.symm⟩
    · constructor
      · intro H hQ
        have := H P 0 (Or.inr (by simp [hQ]))
        exact hP this
      · intro hQ x y h
        rcases h with h | h
        · exact congrArg Prod.fst h
        · exact absurd (congrArg Prod.snd h).symm (by simpa using hQ)
  · intro R A V _ _ _ _ P Q
    refine ⟨fun z hz => ⟨z.2, ?_, ?_⟩, ⟨LinearMap.fst R V V, fun v w h => ?_⟩⟩
    · rcases hz with h | h
      · left; ext <;> simp [h]
      · right; ext <;> simp [h]
    · intro v hv
      rcases hv with h | h
      · rw [h]
      · rw [h]; simp
    · rcases h with h | h
      · have := congrArg Prod.snd h; simp at this; simp [← this]
      · have := congrArg Prod.snd h; simp at this; simp [← this]
