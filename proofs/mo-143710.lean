import OMAStatements.S_mo_143710
import Mathlib

-- Problem: mo-143710
-- Upstream: https://mathoverflow.net/questions/143710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_143710

open SimpleGraph
open scoped Classical

noncomputable local instance {V : Type} [Finite V] : Fintype (SimpleGraph V) :=
  Fintype.ofFinite _

private noncomputable def sign {V : Type} (G : SimpleGraph V) : ℤ :=
  (-1) ^ G.edgeSet.ncard

private noncomputable def connectedGraphs (V : Type) [Finite V] : Finset (SimpleGraph V) :=
  Finset.univ.filter Connected

private theorem mem_connectedGraphs {V : Type} [Finite V] (G : SimpleGraph V) :
    G ∈ connectedGraphs V ↔ G.Connected := by
  simp [connectedGraphs]

private noncomputable def connectedSum (V : Type) [Finite V] : ℤ :=
  ∑ G ∈ connectedGraphs V, sign G

private noncomputable def graphSum (V : Type) [Finite V] : ℤ :=
  ∑ G : SimpleGraph V, sign G

private theorem card_set {V : Type} (s : Set V) [Fintype s] :
    Fintype.card s = s.ncard := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]

private theorem edgeSum_powerset {V : Type} [Fintype V] :
    graphSum V = ∑ t ∈ (⊤ : SimpleGraph V).edgeSet.toFinset.powerset, (-1 : ℤ) ^ t.card := by
  unfold graphSum
  refine Finset.sum_bij' (fun G _ => G.edgeSet.toFinset)
    (fun t _ => SimpleGraph.fromEdgeSet (t : Set (Sym2 V))) ?_ ?_ ?_ ?_ ?_
  · intro G _
    apply Finset.mem_powerset.mpr
    intro e he
    exact Set.mem_toFinset.mpr (SimpleGraph.edgeSet_mono le_top (Set.mem_toFinset.mp he))
  · simp
  · intro G _
    simp [SimpleGraph.fromEdgeSet_edgeSet]
  · intro t ht
    have hs : (t : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).edgeSet := by
      exact fun _ he => Set.mem_toFinset.mp (Finset.mem_powerset.mp ht he)
    have hd : Disjoint (t : Set (Sym2 V)) Sym2.diagSet :=
      Set.disjoint_left.mpr fun _ he => (⊤ : SimpleGraph V).edgeSet_subset_compl_diagSet (hs he)
    have he : (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))).edgeSet = t :=
      (SimpleGraph.edgeSet_eq_iff _ _).mpr ⟨rfl, hd⟩
    apply Finset.coe_injective
    simpa using he
  · intro G _
    rw [sign, Set.ncard_eq_toFinset_card']

-- Expanding the product of one copy of (-1 + 1) for each possible edge.
private theorem graphSum_value {V : Type} [Fintype V] :
    graphSum V = if Fintype.card V ≤ 1 then 1 else 0 := by
  rw [edgeSum_powerset]
  have h := Finset.prod_add (fun _ : Sym2 V => (-1 : ℤ)) (fun _ => 1)
    (⊤ : SimpleGraph V).edgeSet.toFinset
  simp only [neg_add_cancel, Finset.prod_const, one_pow, mul_one] at h
  rw [← h]
  split_ifs with hc
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc
    have he : (⊤ : SimpleGraph V).edgeSet = ∅ := by
      rw [SimpleGraph.edgeSet_eq_empty]
      ext u v
      simp [Subsingleton.elim u v]
    simp [he]
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    apply zero_pow
    exact (Finset.card_pos.mpr ⟨s(u, v), by simpa using huv⟩).ne'

private def join {V : Type} {s : Set V} (A : SimpleGraph s) (B : SimpleGraph (↥sᶜ)) :
    SimpleGraph V :=
  A.spanningCoe ⊔ B.spanningCoe

private theorem spanning_adj {V : Type} {s : Set V} (A : SimpleGraph s) (u v : V) :
    A.spanningCoe.Adj u v ↔ ∃ (hu : u ∈ s) (hv : v ∈ s), A.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [SimpleGraph.spanningCoe, SimpleGraph.map_adj]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
    exact ⟨ha, hb, hab⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, h, rfl, rfl⟩

private theorem join_induce_left {V : Type} {s : Set V}
    (A : SimpleGraph s) (B : SimpleGraph (↥sᶜ)) : (join A B).induce s = A := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  change (join A B).Adj u v ↔ _
  simp [join, hu, hv]

private theorem join_induce_right {V : Type} {s : Set V}
    (A : SimpleGraph s) (B : SimpleGraph (↥sᶜ)) : (join A B).induce sᶜ = B := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  change (join A B).Adj u v ↔ _
  have hu' : u ∉ s := hu
  have hv' : v ∉ s := hv
  simp [join, hu', hv']

private def rootSet {V : Type} (r : V) (G : SimpleGraph V) : Set V :=
  (G.connectedComponentMk r).supp

private theorem mem_rootSet {V : Type} (r : V) (G : SimpleGraph V) :
    r ∈ rootSet r G := rfl

private theorem join_rootSet {V : Type} {r : V} {s : Set V} (hr : r ∈ s)
    (A : SimpleGraph s) (B : SimpleGraph (↥sᶜ)) (hA : A.Connected) :
    rootSet r (join A B) = s := by
  ext v
  constructor
  · change (join A B).connectedComponentMk v = (join A B).connectedComponentMk r → v ∈ s
    intro hv
    have h := (SimpleGraph.ConnectedComponent.exact hv).symm
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    clear hv
    induction h with
    | refl => exact hr
    | tail _ hab ha =>
      rcases (show _ ∨ _ from hab) with hleft | hright
      · obtain ⟨_, hb, _⟩ := (spanning_adj A _ _).mp hleft
        exact hb
      · obtain ⟨hnot, _, _⟩ := (spanning_adj B _ _).mp hright
        exact (hnot ha).elim
  · intro hv
    have h := hA.preconnected ⟨v, hv⟩ ⟨r, hr⟩
    rw [← join_induce_left A B] at h
    exact SimpleGraph.ConnectedComponent.sound
      (h.map (SimpleGraph.Embedding.induce s).toHom)

private theorem join_induce_root {V : Type} (r : V) (G : SimpleGraph V) :
    join (G.induce (rootSet r G)) (G.induce (rootSet r G)ᶜ) = G := by
  ext u v
  simp only [join, sup_adj, spanning_adj, SimpleGraph.induce, SimpleGraph.comap_adj]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
  · intro h
    have hsame := (G.connectedComponentMk r).mem_supp_congr_adj h
    by_cases hu : u ∈ rootSet r G
    · exact Or.inl ⟨hu, hsame.mp hu, h⟩
    · exact Or.inr ⟨hu, fun hv => hu (hsame.mpr hv), h⟩

private theorem spanning_edge_card {V : Type} {s : Set V} (A : SimpleGraph s) :
    A.spanningCoe.edgeSet.ncard = A.edgeSet.ncard := by
  rw [SimpleGraph.spanningCoe, SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Function.Embedding.injective _)

private theorem join_sign {V : Type} [Fintype V] {s : Set V}
    (A : SimpleGraph s) (B : SimpleGraph (↥sᶜ)) : sign (join A B) = sign A * sign B := by
  have hd : Disjoint A.spanningCoe.edgeSet B.spanningCoe.edgeSet := by
    refine Set.disjoint_left.mpr ?_
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro ha hb
      obtain ⟨hu, _, _⟩ := (spanning_adj A u v).mp ha
      obtain ⟨hu', _, _⟩ := (spanning_adj B u v).mp hb
      exact hu' hu
  rw [sign, join, SimpleGraph.edgeSet_sup, Set.ncard_union_eq hd,
    spanning_edge_card, spanning_edge_card, pow_add, sign, sign]

-- A graph with root component s is determined by the two induced graphs.
private theorem root_fiber {V : Type} [Fintype V] (r : V) (s : Set V) :
    (∑ G ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun G => rootSet r G = s), sign G) =
      if r ∈ s then connectedSum s * graphSum (↥sᶜ) else 0 := by
  by_cases hr : r ∈ s
  · rw [if_pos hr]
    symm
    rw [connectedSum, graphSum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product' _ _ (fun A B => sign A * sign B)]
    refine Finset.sum_bij' (fun p _ => join p.1 p.2)
      (fun G _ => (G.induce s, G.induce sᶜ)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, mem_connectedGraphs, Finset.mem_univ, and_true] at hp
      simp [join_rootSet hr _ _ hp]
    · intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
      subst s
      simp only [Finset.mem_product, mem_connectedGraphs, Finset.mem_univ, and_true]
      exact (G.connectedComponentMk r).connected_toSimpleGraph
    · intro p _
      exact Prod.ext (join_induce_left p.1 p.2) (join_induce_right p.1 p.2)
    · intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
      subst s
      exact join_induce_root r G
    · intro p _
      exact (join_sign p.1 p.2).symm
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro G hG
    exact (hr ((Finset.mem_filter.mp hG).2 ▸ mem_rootSet r G)).elim

private theorem sum_near_univ {V : Type} [Fintype V] (F : Set V → ℤ) :
    ∑ s ∈ (Finset.univ : Finset (Set V)).filter (fun s => sᶜ.ncard ≤ 1), F s =
      F Set.univ + ∑ v : V, F ({v} : Set V)ᶜ := by
  let dropVertex : V → Set V := fun v => ({v} : Set V)ᶜ
  have hi : Function.Injective dropVertex := by
    intro v w h
    have he := congrArg (fun s : Set V => sᶜ) h
    simpa [dropVertex] using he
  have hu : Set.univ ∉ (Finset.univ : Finset V).image dropVertex := by
    intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
    have hh := Set.mem_univ v
    rw [← hv] at hh
    exact hh (Set.mem_singleton v)
  have hsets :
      (Finset.univ : Finset (Set V)).filter (fun s => sᶜ.ncard ≤ 1) =
        insert Set.univ ((Finset.univ : Finset V).image dropVertex) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hs
      rcases (show sᶜ.ncard = 0 ∨ sᶜ.ncard = 1 by omega) with hz | ho
      · left
        have he : sᶜ = ∅ := (Set.ncard_eq_zero (s := sᶜ)).mp hz
        simpa using congrArg (fun t : Set V => tᶜ) he
      · right
        obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp ho
        exact ⟨v, by simp [dropVertex, ← hv]⟩
    · rintro (rfl | ⟨v, rfl⟩)
      · simp
      · simp [dropVertex]
  rw [hsets, Finset.sum_insert hu, Finset.sum_image hi.injOn]

private noncomputable def rootWeight {V : Type} [Finite V] (r : V) (s : Set V) : ℤ :=
  if r ∈ s then connectedSum s else 0

-- The complementary graph contributes zero unless the complement has at most one vertex.
private theorem recurrence {V : Type} [Fintype V] (r : V) (hV : 1 < Fintype.card V) :
    0 = rootWeight r Set.univ + ∑ v : V, rootWeight r ({v} : Set V)ᶜ := by
  have h := Finset.sum_fiberwise (Finset.univ : Finset (SimpleGraph V)) (rootSet r) sign
  change _ = graphSum V at h
  simp_rw [root_fiber, graphSum_value, card_set] at h
  rw [if_neg (by omega)] at h
  refine h.symm.trans ?_
  rw [← sum_near_univ (rootWeight r), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : sᶜ.ncard ≤ 1 <;> by_cases hr : r ∈ s <;> simp [rootWeight, hs, hr]

private theorem connectedSum_equiv {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W) :
    connectedSum V = connectedSum W := by
  unfold connectedSum
  refine Finset.sum_bij' (fun G _ => G.map e.toEmbedding)
    (fun G _ => G.comap e) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    exact (mem_connectedGraphs _).mpr
      ((Iso.map e G).connected_iff.mp ((mem_connectedGraphs _).mp hG))
  · intro G hG
    exact (mem_connectedGraphs _).mpr
      ((Iso.comap e G).connected_iff.mpr ((mem_connectedGraphs _).mp hG))
  · intro G _
    exact SimpleGraph.comap_map_eq e.toEmbedding G
  · intro G _
    rw [← SimpleGraph.comap_symm, SimpleGraph.comap_comap]
    simp
  · intro G _
    rw [sign, sign, SimpleGraph.edgeSet_map,
      Set.ncard_image_of_injective _ (Function.Embedding.injective _)]

private theorem singleton_compl_ncard {V : Type} [Fintype V] (v : V) :
    ({v} : Set V)ᶜ.ncard = Fintype.card V - 1 := by
  rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]

private theorem connectedSum_card {V : Type} [Fintype V] {n : ℕ} (h : Fintype.card V = n) :
    connectedSum V = connectedSum (Fin n) :=
  connectedSum_equiv (Fintype.equivOfCardEq (h.trans (Fintype.card_fin n).symm))

private theorem connectedSum_step (m : ℕ) :
    connectedSum (Fin (m + 2)) + (↑(m + 1) : ℤ) * connectedSum (Fin (m + 1)) = 0 := by
  let r : Fin (m + 2) := 0
  have h := (recurrence r (by simp)).symm
  simp only [rootWeight, Set.mem_univ, if_true] at h
  rw [connectedSum_equiv (Equiv.Set.univ _)] at h
  have hs (v : Fin (m + 2)) :
      connectedSum (↥({v} : Set (Fin (m + 2)))ᶜ) = connectedSum (Fin (m + 1)) :=
    connectedSum_card ((card_set _).trans ((singleton_compl_ncard v).trans (by simp)))
  simp_rw [hs, Set.mem_compl_iff, Set.mem_singleton_iff] at h
  rw [← Finset.sum_filter, Finset.filter_ne, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
  simpa using h

private theorem connectedSum_fin (m : ℕ) :
    connectedSum (Fin (m + 1)) = (-1 : ℤ) ^ m * (m.factorial : ℤ) := by
  induction m with
  | zero =>
    have h : ∀ G : SimpleGraph (Fin 1), G.Connected := by
      intro G
      exact (connected_iff_exists_forall_reachable G).mpr ⟨0, fun w => by
        rw [Subsingleton.elim w 0]⟩
    have hset : connectedGraphs (Fin 1) = Finset.univ := by
      ext G
      simp only [mem_connectedGraphs, Finset.mem_univ, iff_true]
      exact h G
    simpa [connectedSum, hset, graphSum] using (graphSum_value (V := Fin 1))
  | succ m ih =>
    have h := connectedSum_step m
    rw [ih] at h
    rw [pow_succ, Nat.factorial_succ]
    push_cast at h ⊢
    linear_combination h

private def coreSubgraph {V : Type} {s : Set V} (A : SimpleGraph s) :
    (⊤ : SimpleGraph V).Subgraph where
  verts := s
  Adj := A.spanningCoe.Adj
  adj_sub := fun h => h.ne
  edge_vert := fun {u v} h => by
    obtain ⟨hu, _, _⟩ := (spanning_adj A u v).mp h
    exact hu
  symm := A.spanningCoe.symm

private theorem coreSubgraph_coe {V : Type} {s : Set V} (A : SimpleGraph s) :
    (coreSubgraph A).coe = A := by
  ext u v
  exact SimpleGraph.map_adj_apply (f := Function.Embedding.subtype (· ∈ s))

private theorem coreSubgraph_inverse {V : Type} (C : (⊤ : SimpleGraph V).Subgraph) :
    coreSubgraph C.coe = C := by
  refine Subgraph.ext rfl ?_
  change C.coe.spanningCoe.Adj = C.spanningCoe.Adj
  rw [Subgraph.spanningCoe_coe]

private theorem exists_coreSubgraph {V : Type} {s : Set V} (C : (⊤ : SimpleGraph V).Subgraph)
    (hverts : C.verts = s) (hconn : C.Connected) :
    ∃ A : SimpleGraph s, A.Connected ∧ coreSubgraph A = C := by
  subst s
  exact ⟨C.coe, Subgraph.connected_iff'.mp hconn, coreSubgraph_inverse C⟩

private theorem coreSubgraph_injective {V : Type} {s : Set V} :
    Function.Injective (coreSubgraph (s := s)) := by
  intro A B h
  exact SimpleGraph.map_injective (Function.Embedding.subtype (· ∈ s))
    (congrArg (fun C : (⊤ : SimpleGraph V).Subgraph => C.spanningCoe) h)

private theorem coreSubgraph_ncard {V : Type} {s : Set V} (A : SimpleGraph s) :
    (coreSubgraph A).edgeSet.ncard = A.edgeSet.ncard := by
  rw [← Subgraph.edgeSet_spanningCoe]
  exact spanning_edge_card A

private theorem cover_iff {V : Type} [Fintype V] (s : Set V) :
    (∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ v ∈ e, v ∈ s) ↔ sᶜ.ncard ≤ 1 := by
  rw [Set.ncard_le_one]
  constructor
  · intro h u hu v hv
    by_contra huv
    obtain ⟨w, hw, hws⟩ := h s(u, v) huv
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hu hws
    · exact hv hws
  · intro h e he
    induction e using Sym2.ind with
    | h u v =>
      by_cases hu : u ∈ s
      · exact ⟨u, Sym2.mem_iff.mpr (Or.inl rfl), hu⟩
      by_cases hv : v ∈ s
      · exact ⟨v, Sym2.mem_iff.mpr (Or.inr rfl), hv⟩
      exact (he (h u hu v hv)).elim

private noncomputable def cores {V : Type} [Fintype V] : Finset (⊤ : SimpleGraph V).Subgraph :=
  Finset.univ.filter (fun C => C.Connected ∧ C.vertsᶜ.ncard ≤ 1)

private noncomputable def weightedSign {V : Type} (k : ℕ) (C : (⊤ : SimpleGraph V).Subgraph) : ℤ :=
  (C.verts.ncard : ℤ) ^ k * (-1) ^ C.edgeSet.ncard

private theorem mem_cores {V : Type} [Fintype V] (C : (⊤ : SimpleGraph V).Subgraph) :
    C ∈ cores ↔ C.Connected ∧ C.vertsᶜ.ncard ≤ 1 := by
  simp [cores]

private theorem core_fiber {V : Type} [Fintype V] (s : Set V) (k : ℕ) :
    (∑ C ∈ cores.filter (fun C => C.verts = s), weightedSign k C) =
      if sᶜ.ncard ≤ 1 then (s.ncard : ℤ) ^ k * connectedSum s else 0 := by
  by_cases hs : sᶜ.ncard ≤ 1
  · rw [if_pos hs, connectedSum, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun A _ => coreSubgraph A) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, mem_cores]
      exact ⟨⟨Subgraph.connected_iff'.mpr ((coreSubgraph_coe A).symm ▸
        (mem_connectedGraphs A).mp hA), hs⟩, rfl⟩
    · exact fun _ _ _ _ hab => coreSubgraph_injective hab
    · intro C hC
      simp only [Finset.mem_filter, mem_cores] at hC
      obtain ⟨A, hA, he⟩ := exists_coreSubgraph C hC.2 hC.1.1
      exact ⟨A, (mem_connectedGraphs A).mpr hA, he⟩
    · intro A _
      rw [weightedSign, coreSubgraph_ncard, sign]
      rfl
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro C hC
    simp only [Finset.mem_filter, mem_cores] at hC
    exact (hs (hC.2 ▸ hC.1.2)).elim

private theorem core_sum {V : Type} [Fintype V] (k : ℕ) :
    (∑ C ∈ cores (V := V), weightedSign k C) =
      ((Set.univ : Set V).ncard : ℤ) ^ k * connectedSum (↥(Set.univ : Set V)) +
       ∑ v : V, ((({v} : Set V)ᶜ).ncard : ℤ) ^ k * connectedSum (↥({v} : Set V)ᶜ) := by
  rw [← Finset.sum_fiberwise cores SimpleGraph.Subgraph.verts (weightedSign k),
    ← sum_near_univ (fun s => (s.ncard : ℤ) ^ k * connectedSum s), Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => core_fiber s k

private theorem f_as_sums {V : Type} [Fintype V] (k : ℕ) :
    OMA.S_mo_143710.f (⊤ : SimpleGraph V) k = (-1 : ℤ) ^ (Fintype.card V + 1) *
      (((Set.univ : Set V).ncard : ℤ) ^ k * connectedSum (↥(Set.univ : Set V)) +
       ∑ v : V, ((({v} : Set V)ᶜ).ncard : ℤ) ^ k * connectedSum (↥({v} : Set V)ᶜ)) := by
  unfold OMA.S_mo_143710.f
  apply congrArg (fun x : ℤ => (-1) ^ (Fintype.card V + 1) * x)
  refine Eq.trans (Finset.sum_congr (s₂ := cores (V := V)) ?_ ?_) (core_sum (V := V) k)
  · ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cores, cover_iff]
  · intro C _
    rfl

end OMA.Aux_mo_143710

open OMA.Aux_mo_143710 in
theorem OMA.solution : type_of% @OMA.S_mo_143710.main := by
  intro n k hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [f_as_sums, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
    connectedSum_equiv (Equiv.Set.univ _), connectedSum_fin (m + 1)]
  have hs (v : Fin (m + 2)) : ({v} : Set (Fin (m + 2)))ᶜ.ncard = m + 1 := by
    simpa using singleton_compl_ncard v
  have hc (v : Fin (m + 2)) :
      connectedSum (↥({v} : Set (Fin (m + 2)))ᶜ) = (-1 : ℤ) ^ m * (m.factorial : ℤ) := by
    rw [connectedSum_card ((card_set _).trans (hs v)), connectedSum_fin]
  simp_rw [hs, hc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsign : (-1 : ℤ) ^ (m + 2 + 1) * (-1) ^ m = -1 := by
    rw [← pow_add, show m + 2 + 1 + m = 2 * m + 3 by omega, pow_add, pow_mul]
    norm_num
  have hsign' : (-1 : ℤ) ^ (m + 2 + 1) * (-1) ^ (m + 1) = 1 := by
    rw [pow_succ (-1 : ℤ) m, ← mul_assoc, hsign]
    norm_num
  calc
    _ = (↑(m + 2) : ℤ) ^ (k + 1) * ((m + 1).factorial : ℤ) -
          (↑(m + 2) : ℤ) * (↑(m + 1) : ℤ) ^ (k + 1) * (m.factorial : ℤ) := by
      linear_combination
        ((↑(m + 2) : ℤ) ^ (k + 1) * ((m + 1).factorial : ℤ)) * hsign' +
        ((↑(m + 2) : ℤ) * (↑(m + 1) : ℤ) ^ (k + 1) * (m.factorial : ℤ)) * hsign
    _ = _ := by
      have hcast : ((↑(m + 2) : ℤ) - 1) = (↑(m + 1) : ℤ) := by push_cast; ring
      rw [hcast, pow_succ _ k, pow_succ _ k, Nat.factorial_succ (m + 1),
        Nat.factorial_succ m]
      push_cast
      ring
