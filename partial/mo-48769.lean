import OMAStatements.S_mo_48769
import Mathlib
-- ID: mo-48769
-- UTC: 2026-12-22T16:59:26Z
-- Source: 73514c648552755651c0cbf978459c94e0453884
-- Model: GPT-6
-- The missing step for general K is to obtain a common manifold on a
-- relatively clopen neighborhood, which can contain a whole component.

open scoped ContDiff
open OMA.S_mo_48769 Set

theorem OMA.partial_1 {N l : ℕ} {K : Set (Ambient N)} (hc : IsCompact K)
    (h : ∀ x : K, ∃ A : Set K, IsClopen A ∧ x ∈ A ∧
      ∃ S, IsSmoothSubmanifold l S ∧ ∀ y ∈ A, y.val ∈ S) :
    ∃ S, IsSmoothSubmanifold l S ∧ K ⊆ S := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let P := fun t : Set K => ∃ A : Set K, IsClopen A ∧ t ⊆ A ∧
    ∃ S, IsSmoothSubmanifold l S ∧ ∀ y ∈ A, y.val ∈ S
  have loc : ∀ {S T U : Set (Ambient N)}, IsSmoothSubmanifold l S →
      IsOpen U → S ∩ U = T ∩ U → ∀ x ∈ S ∩ U,
      ∃ (e : OpenPartialHomeomorph (Ambient N) (Ambient N))
        (V : Submodule ℝ (Ambient N)), x ∈ e.source ∧ Module.finrank ℝ V = l ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        ∀ y ∈ e.source, (y ∈ T ↔ e y ∈ V) := by
    intro S T U hs hu he x hx
    obtain ⟨e, V, hx', hd, hf, hg, hv⟩ := hs x hx.1
    refine ⟨e.restrOpen U hu, V, ⟨hx', hx.2⟩, hd, hf.mono inter_subset_left,
      hg.mono (fun _ hy => hy.1), ?_⟩
    intro y hy
    change y ∈ e.source ∩ U at hy
    change y ∈ T ↔ e y ∈ V
    rw [← hv y hy.1]
    have eq := Set.ext_iff.mp he y
    simpa [hy.2] using eq.symm
  have all : P univ := by
    apply isCompact_univ.induction_on (p := P)
    · exact ⟨∅, isClopen_empty, Subset.rfl, ∅, by simp [IsSmoothSubmanifold], by simp⟩
    · rintro s t st ⟨A, ha, ta, hA⟩
      exact ⟨A, ha, st.trans ta, hA⟩
    · rintro s t ⟨A, ha, sa, S, hs, hS⟩ ⟨B, hb, tb, T, ht, hT⟩
      have dis : Disjoint (Subtype.val '' A) (Subtype.val '' (B \ A)) := by
        rw [disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
        exact hy.2 (Subtype.val_injective he ▸ hx)
      obtain ⟨U, V, hu, hv, au, bv, uv⟩ := normal_separation
        (ha.1.isCompact.image continuous_subtype_val).isClosed
        ((hb.diff ha).1.isCompact.image continuous_subtype_val).isClosed dis
      refine ⟨A ∪ B, ha.union hb, union_subset_union sa tb, (S ∩ U) ∪ (T ∩ V), ?_, ?_⟩
      · intro x hx
        rcases hx with hx | hx
        · apply loc hs hu _ x hx
          ext y
          have hdis : y ∈ U → y ∉ V := fun h => disjoint_left.mp uv h
          simp only [mem_union, mem_inter_iff]
          tauto
        · apply loc ht hv _ x hx
          ext y
          have hdis : y ∈ U → y ∉ V := fun h => disjoint_left.mp uv h
          simp only [mem_union, mem_inter_iff]
          tauto
      · intro y hy
        by_cases ya : y ∈ A
        · exact Or.inl ⟨hS y ya, au ⟨y, ya, rfl⟩⟩
        · have yb := hy.resolve_left ya
          exact Or.inr ⟨hT y yb, bv ⟨y, ⟨yb, ya⟩, rfl⟩⟩
    · intro x _
      obtain ⟨A, ha, xa, hA⟩ := h x
      exact ⟨A, mem_nhdsWithin_of_mem_nhds (ha.2.mem_nhds xa), A, ha, Subset.rfl, hA⟩
  obtain ⟨A, _, ua, S, hs, hS⟩ := all
  exact ⟨S, hs, fun x hx => hS ⟨x, hx⟩ (ua (mem_univ _))⟩

theorem OMA.partial_2 {N l : ℕ} {K : Set (Ambient N)} (hc : IsCompact K)
    [TotallyDisconnectedSpace K] (h : ∀ x ∈ K, ∃ U S : Set (Ambient N),
      IsOpen U ∧ x ∈ U ∧ IsSmoothSubmanifold l S ∧ K ∩ U ⊆ S) :
    ∃ S, IsSmoothSubmanifold l S ∧ K ⊆ S := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  apply OMA.partial_1 hc
  intro x
  obtain ⟨U, S, hu, xu, hs, sub⟩ := h x x.property
  obtain ⟨A, ha, xa, au⟩ := compact_exists_isClopen_in_isOpen
    (hu.preimage (continuous_subtype_val (p := fun y => y ∈ K))) (x := x) xu
  exact ⟨A, ha, xa, S, hs, fun y hy => sub ⟨y.property, au hy⟩⟩

