import OMAStatements.S_arxiv_2007_06066
-- ID: arxiv-2007.06066
-- UTC: 2026-12-26T16:54:58Z
-- Source: c589bf2637bca4f14aec91d46aa590eb93a86bf6
-- Model: GPT-6
-- Missing: graphs whose remaining edges all have endpoint degree sum at least six.
open SimpleGraph OMA.S_arxiv_2007_06066

set_option maxHeartbeats 2000000 in
theorem OMA.partial_1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 3 ≤ G.maxDegree)
    (peel : ∀ H : SimpleGraph (Fin n), H ≤ G → H ≠ ⊥ →
      ∃ v w, H.Adj v w ∧ (H.neighborSet v).ncard + (H.neighborSet w).ncard ≤ 5) :
    linearArboricity G = 2 := by
  classical
  have adjc {H : SimpleGraph (Fin n)} {k : ℕ} {c : Sym2 (Fin n) → Fin k}
      {i : Fin k} {a b : Fin n} :
      (colorClass H c i).Adj a b ↔ H.Adj a b ∧ c s(a,b) = i := by
    simp only [colorClass, fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h,h.1.ne⟩⟩
  have build (H : SimpleGraph (Fin n)) (le : H ≤ G) :
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c := by
    induction H using WellFounded.induction (measure (fun J : SimpleGraph (Fin n) => J.edgeSet.ncard)).wf with
    | h H ih =>
      by_cases empty : H = ⊥
      · subst H
        refine ⟨fun _ => 0, fun i => ?_⟩
        have eq : colorClass (⊥ : SimpleGraph (Fin n)) (fun _ => (0 : Fin 2)) i = ⊥ := by
          ext; simp [adjc]
        rw [eq]
        exact ⟨isAcyclic_bot, by simp⟩
      obtain ⟨v,w,e,bound⟩ := peel H le empty
      let J := H.deleteEdges {s(v,w)}
      have jl : J ≤ H := fun _ _ h => (deleteEdges_adj.mp h).1
      have jlt : J < H := lt_of_le_not_ge jl (fun h => (deleteEdges_adj.mp (h e)).2 rfl)
      obtain ⟨c,hc⟩ := ih J (Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr jlt)) (jl.trans le)
      let C := colorClass J c
      have drop (a b : Fin n) (hab : H.Adj a b) (he : s(a,b) = s(v,w)) :
          (J.neighborSet a).ncard < (H.neighborSet a).ncard := by
        refine Set.ncard_lt_ncard ?_
        exact ⟨neighborSet_mono jl a, fun h => (deleteEdges_adj.mp (h (show b ∈ H.neighborSet a from hab))).2 he⟩
      have split (a : Fin n) :
          ((C 0).neighborSet a).ncard + ((C 1).neighborSet a).ncard = (J.neighborSet a).ncard := by
        have dis : Disjoint ((C 0).neighborSet a) ((C 1).neighborSet a) := by
          apply Set.disjoint_left.mpr
          intro b hb hb'
          exact absurd ((adjc.mp hb).2.symm.trans (adjc.mp hb').2) (by decide)
        rw [← Set.ncard_union_eq dis]
        congr 1
        ext b
        simp only [C, Set.mem_union, mem_neighborSet, adjc]
        have : c s(a,b) = 0 ∨ c s(a,b) = 1 := by omega
        tauto
      obtain ⟨i,hi⟩ : ∃ i : Fin 2,
          ((C i).neighborSet v).ncard + ((C i).neighborSet w).ncard ≤ 1 := by
        have := drop v w e rfl
        have hw := drop w v e.symm (Sym2.eq_swap ..)
        have sv := split v
        have sw := split w
        by_cases z : ((C 0).neighborSet v).ncard + ((C 0).neighborSet w).ncard ≤ 1
        · exact ⟨0,z⟩
        · exact ⟨1,by omega⟩
      let c' := Function.update c s(v,w) i
      refine ⟨c', fun j => ?_⟩
      have eq : colorClass H c' j = if j = i then C j ⊔ edge v w else C j := by
        ext a b
        by_cases h : s(a,b) = s(v,w)
        · have pairs := Sym2.eq_iff.mp h
          have ne := e.ne
          rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
            split <;> simp_all only [sup_adj, edge_adj, C, J, deleteEdges_adj,
              Set.mem_singleton_iff, c', Function.update_apply] <;> grind [Adj.symm]
        · have pairs := mt Sym2.eq_iff.mpr h
          split <;> simp only [adjc, sup_adj, edge_adj, C, J, deleteEdges_adj,
            Set.mem_singleton_iff, c', Function.update_apply, if_neg h] <;> tauto
      rw [eq]
      split
      · subst j
        have iso (a b : Fin n) (ne : a ≠ b) (zero : ((C i).neighborSet a).ncard = 0) :
            ¬ (C i).Reachable a b := by
          rintro ⟨p⟩
          cases p with
          | nil => exact ne rfl
          | cons h _ => exact (show 0 < ((C i).neighborSet a).ncard from (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,h⟩).ne' zero
        have nr : ¬ (C i).Reachable v w := by
          by_cases h : ((C i).neighborSet v).ncard = 0
          · exact iso v w e.ne h
          · exact fun r => iso w v e.ne.symm (by omega) r.symm
        refine ⟨(hc i).1.sup_edge_of_not_reachable nr, fun a => ?_⟩
        by_cases av : a = v
        · subst a
          have sub : (C i ⊔ edge v w).neighborSet v ⊆ insert w ((C i).neighborSet v) := by
            intro b; simp only [mem_neighborSet, sup_adj, edge_adj, Set.mem_insert_iff]; tauto
          exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans (by omega))
        by_cases aw : a = w
        · subst a
          have sub : (C i ⊔ edge v w).neighborSet w ⊆ insert v ((C i).neighborSet w) := by
            intro b; simp only [mem_neighborSet, sup_adj, edge_adj, Set.mem_insert_iff]; tauto
          exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans (by omega))
        exact (Set.ncard_le_ncard (show (C i ⊔ edge v w).neighborSet a ⊆ (C i).neighborSet a by
          intro b; simp [edge_adj, av, aw])).trans ((hc i).2 a)
      · exact hc j
  let S := {k | ∃ c : Sym2 (Fin n) → Fin k, IsLinearColoring G c}
  have two : 2 ∈ S := build G le_rfl
  change sInf S = 2
  refine le_antisymm (Nat.sInf_le two) ?_
  obtain ⟨c,hc⟩ := Nat.sInf_mem (show S.Nonempty from ⟨2,two⟩)
  by_contra! h
  have small := G.maxDegree_le_of_forall_degree_le 2 (by
    intro v
    let i := c s(v,v)
    have sub : G.neighborSet v ⊆ (colorClass G c i).neighborSet v := by
      intro w hw
      exact adjc.mpr ⟨hw,Fin.ext (by have := (c s(v,w)).isLt; have := i.isLt; omega)⟩
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact (Set.ncard_le_ncard sub).trans ((hc i).2 v))
  omega

theorem OMA.partial_2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (hd : G.maxDegree ∈ ({3,4} : Finset ℕ))
    (sep : ∀ v w u, G.Adj v w → G.Adj v u → G.degree w = 4 → G.degree u = 4 → w = u) :
    linearArboricity G = 2 := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  apply OMA.partial_1 G (by omega)
  intro H le ne
  let s := Finset.univ.filter (fun v => ∃ w, H.Adj v w)
  have mem (a : Fin n) : a ∈ s ↔ ∃ b, H.Adj a b := by simp [s]
  have sn : s.Nonempty := by
    by_contra hn
    apply ne
    ext a b
    exact iff_of_false (fun h => hn ⟨a,(mem a).mpr ⟨b,h⟩⟩) (by simp)
  obtain ⟨v,hv,small⟩ := deg s sn
  obtain ⟨w,e⟩ := (mem v).mp hv
  have sub : H.neighborSet v ⊆ ↑(s.filter (G.Adj v)) := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨(mem b).mpr ⟨v,Adj.symm hb⟩,le hb⟩
  have low := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at low
  have maxd (a : Fin n) : (H.neighborSet a).ncard ≤ G.degree a := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact Set.ncard_le_ncard (neighborSet_mono le a)
  by_contra! h
  have four (a : Fin n) (ha : H.Adj v a) : G.degree a = 4 := by
    have := h v a ha
    have := maxd a
    have := G.degree_le_maxDegree a
    omega
  have one : (H.neighborSet v).ncard ≤ 1 := by
    refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
    intro a ha b hb
    exact sep v a b (le ha) (le hb) (four a ha) (four b hb)
  have := h v w e
  have := maxd w
  have := four w e
  omega

-- In a counterexample a degree-four pivot must support at least two
-- distinct two-edge paths to other degree-four vertices.
theorem OMA.partial_3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (hd : G.maxDegree ∈ ({3,4} : Finset ℕ))
    (bad : linearArboricity G ≠ 2) :
    ∃ v, G.degree v = 4 ∧
      2 ≤ {a | G.Adj v a ∧ ∃ b, b ≠ v ∧ G.Adj a b ∧ G.degree b = 4}.ncard := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have stuck : ¬ (∀ H : SimpleGraph (Fin n), H ≤ G → H ≠ ⊥ →
      ∃ v w, H.Adj v w ∧ (H.neighborSet v).ncard + (H.neighborSet w).ncard ≤ 5) :=
    fun h => bad (OMA.partial_1 G (by omega) h)
  push Not at stuck
  obtain ⟨H,le,ne,h⟩ := stuck
  let d := fun v => (H.neighborSet v).ncard
  have maxd (a : Fin n) : d a ≤ G.degree a := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact Set.ncard_le_ncard (neighborSet_mono le a)
  have four (a : Fin n) : G.degree a ≤ 4 := (G.degree_le_maxDegree a).trans (by omega)
  have cap (a : Fin n) : d a ≤ 4 := (maxd a).trans (four a)
  change ∀ a b, H.Adj a b → 5 < d a + d b at h
  let s := Finset.univ.filter (fun v => 3 ≤ d v)
  have mem (a : Fin n) : a ∈ s ↔ 3 ≤ d a := by simp [s]
  have sn : s.Nonempty := by
    by_contra hn
    have low (a : Fin n) : d a < 3 := lt_of_not_ge (fun ha => hn ⟨a,(mem a).mpr ha⟩)
    apply ne
    ext a b
    refine iff_of_false (fun e => ?_) (by simp)
    have := h a b e
    have := low a
    have := low b
    omega
  obtain ⟨v,hv,small⟩ := deg s sn
  let t : Set (Fin n) := ↑(s.filter (G.Adj v))
  have ct : t.ncard ≤ 2 := by simpa only [t, Set.ncard_coe_finset] using small
  have dv := (mem v).mp hv
  have count : d v ≤ (H.neighborSet v \ t).ncard + t.ncard :=
    Set.ncard_le_ncard_sdiff_add_ncard _ _
  have low (a : Fin n) (ha : a ∈ H.neighborSet v \ t) : d a = 2 := by
    have nh : ¬ 3 ≤ d a := fun e => ha.2 (Finset.mem_filter.mpr ⟨(mem a).mpr e,le ha.1⟩)
    have := h v a ha.1
    have := cap v
    omega
  obtain ⟨a,ha⟩ := (Set.ncard_pos (Set.toFinite (H.neighborSet v \ t))).mp (by omega)
  have := low a ha
  have := h v a ha.1
  have := maxd v
  have := four v
  refine ⟨v,by omega,le_trans (show 2 ≤ (H.neighborSet v \ t).ncard by omega)
    (Set.ncard_le_ncard ?_)⟩
  intro u hu
  have du := low u hu
  obtain ⟨b,hb,hne⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
    (show ({v} : Set (Fin n)).ncard < (H.neighborSet u).ncard by rw [Set.ncard_singleton]; change 1 < d u; omega)
  have := h u b hb
  have := maxd b
  have := four b
  exact ⟨le hu.1,b,hne,le hb,by omega⟩
