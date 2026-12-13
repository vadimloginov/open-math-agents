import OMAStatements.S_mo_351100
import Mathlib

-- Problem: mo-351100
-- Upstream: https://mathoverflow.net/questions/351100
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_351100

theorem OMA.solution : type_of% @OMA.S_mo_351100.main := by
  intro S _ _ _
  have ext (p : S × Set.Ico (0 : ℝ) 1) :
      (betaProjSnd S (stoneCechUnit p)).val = p.2.val := by
    have h : Continuous (projSnd S) := (continuous_subtype_val.comp continuous_snd).subtype_mk _
    exact congrArg Subtype.val (stoneCechExtend_stoneCechUnit h p)
  ext x
  change betaProjSnd S x = ⟨1, _⟩ ↔ x ∉ Set.range stoneCechUnit
  constructor
  · rintro h ⟨p, rfl⟩
    exact p.2.property.2.ne ((ext p).symm.trans (congrArg Subtype.val h))
  · intro hx
    apply Subtype.ext
    change (betaProjSnd S x).val = 1
    by_contra hn
    obtain ⟨r, hr, hr1⟩ := exists_between (lt_of_le_of_ne (betaProjSnd S x).property.2 hn)
    let f : S × Set.Icc (0 : ℝ) r → S × Set.Ico (0 : ℝ) 1 :=
      fun p => (p.1, ⟨p.2.val, p.2.property.1, p.2.property.2.trans_lt hr1⟩)
    have hf : Continuous f :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have hc : Continuous (betaProjSnd S) := continuous_stoneCechExtend _
    have cover : x ∈ Set.range (stoneCechUnit ∘ f) ∪
        {y | r ≤ (betaProjSnd S y).val} := by
      refine denseRange_stoneCechUnit.induction_on x ?_ ?_
      · exact (isCompact_range (continuous_stoneCechUnit.comp hf)).isClosed.union
          (isClosed_le continuous_const (continuous_subtype_val.comp hc))
      · intro p
        rcases le_total p.2.val r with h | h
        · exact Or.inl ⟨(p.1, ⟨p.2.val, p.2.property.1, h⟩), rfl⟩
        · exact Or.inr (h.trans_eq (ext p).symm)
    obtain ⟨p, hp⟩ := cover.resolve_right hr.not_ge
    exact hx ⟨f p, hp⟩
