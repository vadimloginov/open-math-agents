import OMAStatements.S_mo_295456
import Mathlib

-- Problem: mo-295456
-- Upstream: https://mathoverflow.net/questions/295456
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_295456.main := by
  intro X _ I F hI hF hlocal
  let U := interior (Iᶜ ∪ F)
  have agree : ∀ x ∈ I, x ∈ F ↔ x ∈ U := by
    intro x hx
    constructor
    · intro xf
      obtain ⟨r, hr, h⟩ := hlocal x hx
      apply mem_interior_iff_mem_nhds.mpr
      refine Metric.mem_nhds_iff.mpr ⟨r, hr, ?_⟩
      intro y hy
      by_cases yi : y ∈ I
      · exact Or.inr (Classical.byContradiction fun yf => h y yi (Metric.mem_ball.mp hy) yf xf)
      · exact Or.inl yi
    · intro xu
      exact (show x ∈ Iᶜ ∪ F from interior_subset xu).resolve_left (fun hn => hn hx)
  have allF : (∃ x ∈ I, x ∈ F) → I ⊆ F := by
    rintro ⟨x, xi, xf⟩ y yi
    by_contra yf
    have cover : I ⊆ U ∪ Fᶜ := by
      intro z zi
      exact (Classical.em (z ∈ F)).imp (agree z zi).mp id
    obtain ⟨z, zi, zu, zf⟩ := hI U Fᶜ isOpen_interior hF.isOpen_compl cover
      ⟨x, xi, (agree x xi).mp xf⟩ ⟨y, yi, yf⟩
    exact zf ((agree z zi).mpr zu)
  refine ⟨⟨U, isOpen_interior, ?_⟩, ?_, ?_, allF⟩
  · ext x
    exact and_congr_left (agree x)
  · by_cases h : ∃ x ∈ I, x ∈ F
    · exact Or.inr (allF h)
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx.2, hx.1⟩)
  · rintro ⟨y, yi, yf⟩
    exact Set.disjoint_left.mpr fun {x} xf xi => yf (allF ⟨x, xi, xf⟩ yi)
