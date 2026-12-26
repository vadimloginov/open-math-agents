import OMAStatements.S_mo_92421
import Mathlib.Data.Set.Card
import Mathlib.Order.WellFoundedSet
-- ID: mo-92421
-- UTC: 2026-12-26T15:41:07Z
-- SHA: 2127697b5adf37c3a1d4a44d73d6d9ac454dba98
-- Model: GPT-6
-- It remains to exclude infinite antichains of embedded graphs.
open OMA.S_mo_92421 Relation

theorem OMA.partial_1 (G H : PlaneGraph) (h : ReflTransGen MinorStep G H) :
    H.vertices.ncard + H.edges.ncard ≤ G.vertices.ncard + G.edges.ncard ∧
    (G.vertices.ncard + G.edges.ncard ≤ H.vertices.ncard + H.edges.ncard →
      ReflTransGen MinorStep H G) := by
  have step (A B : PlaneGraph) (s : MinorStep A B) :
      B.vertices.ncard + B.edges.ncard ≤ A.vertices.ncard + A.edges.ncard ∧
      (A.vertices.ncard + A.edges.ncard ≤ B.vertices.ncard + B.edges.ncard → MinorStep B A) := by
    rcases s with ⟨v,e⟩ | ⟨m,f,⟨hc,hz,ht⟩,hf,v,e⟩ | ⟨a,m,ha,_,_,_,_,v,e⟩
    · have hv := Set.ncard_le_ncard v A.finiteVertices
      have he := Set.ncard_le_ncard e A.finiteEdges
      refine ⟨Nat.add_le_add hv he, fun hle => Or.inl ⟨?_,?_⟩⟩
      · exact (Set.eq_of_subset_of_ncard_le v (by omega) A.finiteVertices).symm.subset
      · exact (Set.eq_of_subset_of_ncard_le e (by omega) A.finiteEdges).symm.subset
    · constructor
      · rw [v,e]
        exact Nat.add_le_add (Set.ncard_image_le A.finiteVertices) (Set.ncard_image_le A.finiteEdges)
      intro _
      refine Or.inr (Or.inl ⟨fun p => m (unitInterval.symm p.1, f.symm p.2), f.symm,
        ⟨hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (f.symm.continuous.comp continuous_snd)), ?_, ?_⟩, ?_, ?_, ?_⟩)
      · intro x
        simp [← hf]
      · intro t _
        by_cases ht1 : unitInterval.symm t = 1
        · exact ⟨f.symm.trans f, fun x => by simp only [ht1, Homeomorph.trans_apply, hf]⟩
        obtain ⟨g,hg⟩ := ht _ ht1
        exact ⟨f.symm.trans g, fun x => hg _⟩
      · intro x
        simp [hz]
      · rw [v, Set.image_image]
        simp
      · rw [e, Set.image_image]
        simp [Set.image_image]
    · have hv : B.vertices.ncard ≤ A.vertices.ncard := v ▸ Set.ncard_image_le A.finiteVertices
      have he : B.edges.ncard < A.edges.ncard := by
        rw [e]
        exact lt_of_le_of_lt (Set.ncard_image_le A.finiteEdges.sdiff)
          (Set.ncard_sdiff_singleton_lt_of_mem ha A.finiteEdges)
      exact ⟨by omega, fun hle => by omega⟩
  induction h with
  | refl => exact ⟨le_rfl, fun _ => .refl⟩
  | tail h s ih =>
    obtain ⟨h₁,h₂⟩ := step _ _ s
    obtain ⟨h₃,h₄⟩ := ih
    exact ⟨h₁.trans h₃, fun hle => (h₄ (hle.trans h₁)).head (h₂ (h₃.trans hle))⟩

theorem OMA.partial_2
    (anti : ∀ F : ℕ → PlaneGraph, ∃ i j : ℕ, i < j ∧
      (ReflTransGen MinorStep (F j) (F i) ∨ ReflTransGen MinorStep (F i) (F j))) :
    type_of% @OMA.S_mo_92421.main := by
  intro G
  obtain ⟨g,hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq
    (fun n => (G n).vertices.ncard + (G n).edges.ncard)
  obtain ⟨i,j,hij,h⟩ := anti (G ∘ g)
  exact ⟨g i,g j,g.strictMono hij,h.elim id fun s => (OMA.partial_1 _ _ s).2 (hg i j hij.le)⟩
