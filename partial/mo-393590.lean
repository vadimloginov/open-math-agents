import OMAStatements.S_mo_393590
-- ID: mo-393590
-- UTC: 2026-12-26T14:22:28Z
-- SHA: 29abac24ba0ec52506c8bb98e843b314a31199da
-- Model: GPT-6
-- Missing: deduce a finite-index subgroup with finite conjugacy classes
-- from amenability and automaticity.
open OMA.S_mo_393590 Subgroup

theorem OMA.partial_1 (G : Type) [Group G] (ha : IsAutomatic G) :
    IsVirtuallyAbelian G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧
      ∀ x : H, (centralizer ({x} : Set H)).FiniteIndex := by
  classical
  constructor
  · rintro ⟨H, hi, hc⟩
    refine ⟨H, hi, fun x => ?_⟩
    have he : centralizer ({x} : Set H) = ⊤ := by
      apply top_unique
      intro y _
      rw [mem_centralizer_singleton_iff]
      apply Subtype.ext
      first | exact hc _ x.property _ y.property | exact hc _ y.property _ x.property
    rw [he]
    infer_instance
  rintro ⟨H, hi, hc⟩
  obtain ⟨A, inst, e, L, k, _, cover, _⟩ := ha
  haveI : Group.FG G := by
    refine Group.fg_iff.mpr ⟨Set.range e, top_unique ?_, Set.finite_range e⟩
    intro g _
    obtain ⟨w, _, rfl⟩ := cover g
    apply Subgroup.list_prod_mem
    intro a h
    exact subset_closure (by obtain ⟨b, _, rfl⟩ := List.mem_map.mp h; exact ⟨b, rfl⟩)
  obtain ⟨S, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  haveI := hf.to_subtype
  have hz : (center H).FiniteIndex := by
    rw [center_eq_infi' hs]
    exact finiteIndex_iInf fun i => hc i
  refine ⟨(center H).map H.subtype, ⟨?_⟩, ?_⟩
  · rw [index_map_subtype]
    exact mul_ne_zero hz.index_ne_zero hi.index_ne_zero
  · rintro _ ⟨a, ha', rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg H.subtype (mem_center_iff.mp hb a)
