import OMAStatements.S_mo_407222
-- ID: mo-407222
-- UTC: 2026-12-26T09:41:36Z
-- SHA: 5c4c9b62d5a9fa3f0a8e528577bdc8d5086f695b
-- Model: unknown
-- The infinite root, spatial convergence and corner comparisons remain.
open OMA.S_mo_407222 SimpleGraph Finset
open scoped Classical

theorem OMA.partial_1 {V : Type} [Fintype V] (H : SimpleGraph V) (k : ℕ) :
    (∑ c : V → Fin k, if ∀ v w, H.Adj v w → c v = c w then (1 : ℤ) else 0) =
    (k : ℤ) ^ Nat.card H.ConnectedComponent := by
  classical
  let P := fun c : V → Fin k => ∀ v w, H.Adj v w → c v = c w
  let e : (H.ConnectedComponent → Fin k) ≃ {c // P c} :=
    { toFun := fun f => ⟨fun v => f (H.connectedComponentMk v),
        fun _ _ h => congrArg f (ConnectedComponent.sound h.reachable)⟩
      invFun := fun c => Quot.lift c.val (by
        intro v w (h : H.Reachable v w)
        obtain ⟨p⟩ := h
        induction p with
        | nil => rfl
        | cons h _ ih => exact (c.property _ _ h).trans ih)
      left_inv := fun f => by funext x; induction x using Quot.ind; rfl
      right_inv := fun c => by apply Subtype.ext; rfl }
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change ((univ.filter P).card : ℤ) = _
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow]

theorem OMA.partial_2 {α : Type} [DecidableEq α] (E A C : Finset α) (hc : C ⊆ E) :
    (∑ B ∈ E.powerset, if A ⊆ B ∧ B ⊆ C then (-1 : ℤ) ^ (B.card - A.card) else 0) =
    if A = C then 1 else 0 := by
  classical
  by_cases h : A ⊆ C
  · rw [← sum_filter]
    trans ∑ D ∈ (C \ A).powerset, (-1 : ℤ) ^ D.card
    · apply sum_bij' (fun B _ => B \ A) (fun D _ => D ∪ A)
      · simp only [mem_filter, mem_powerset]
        grind
      · simp only [mem_filter, mem_powerset]
        grind
      · simp only [mem_filter, mem_powerset]
        grind
      · simp only [mem_powerset]
        grind
      · intro B hb
        rw [card_sdiff_of_subset (mem_filter.mp hb).2.1]
    · simp only [sum_powerset_neg_one_pow_card, sdiff_eq_empty_iff_subset]
      grind
  · rw [if_neg (show A ≠ C by grind)]
    exact sum_eq_zero fun B _ => if_neg fun p => h (p.1.trans p.2)

theorem OMA.partial_3 {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (A : Finset (Sym2 V)) :
    exactEdgeCount G.edgeSet.toFinite.toFinset A k =
      ∑ c : V → Fin k, if A = (monoGraph G c).edgeSet.toFinite.toFinset then (1 : ℤ) else 0 := by
  classical
  let E := G.edgeSet.toFinite.toFinset
  let C := fun c : V → Fin k => (monoGraph G c).edgeSet.toFinite.toFinset
  have hc : ∀ c, C c ⊆ E := by
    intro c e
    induction e using Sym2.ind with
    | _ v w =>
      simp only [C, E, Set.Finite.mem_toFinset, mem_edgeSet]
      exact fun h => h.1
  unfold exactEdgeCount
  trans ∑ B ∈ E.powerset, ∑ c : V → Fin k,
    if A ⊆ B ∧ B ⊆ C c then (-1 : ℤ) ^ (B.card - A.card) else 0
  · apply sum_congr rfl
    intro B hb
    have sub : B ⊆ E := mem_powerset.mp hb
    by_cases h : A ⊆ B
    · rw [if_pos h, ← OMA.partial_1, mul_sum]
      apply sum_congr rfl
      intro c _
      have eq : (∀ v w, (fromEdgeSet (B : Set (Sym2 V))).Adj v w → c v = c w) ↔ B ⊆ C c := by
        constructor
        · intro f e he
          induction e using Sym2.ind with
          | _ v w =>
            have g := sub he
            simp only [E, Set.Finite.mem_toFinset, mem_edgeSet] at g
            simp only [C, Set.Finite.mem_toFinset, mem_edgeSet]
            exact ⟨g, f v w ((fromEdgeSet_adj _).mpr ⟨he, g.ne⟩)⟩
        · intro f v w hv
          have g := f ((fromEdgeSet_adj _).mp hv).1
          simp only [C, Set.Finite.mem_toFinset, mem_edgeSet] at g
          exact g.2
      simp only [eq, h, true_and, mul_ite, mul_one, mul_zero]
    · simp [h]
  · rw [sum_comm]
    exact sum_congr rfl fun c _ => OMA.partial_2 E A (C c) (hc c)

theorem OMA.partial_4 {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (f : SimpleGraph V → ℚ) :
    (∑ c : V → Fin k, f (monoGraph G c)) / (k : ℚ) ^ Fintype.card V =
      edgeAverage G k f := by
  classical
  unfold edgeAverage
  dsimp only
  simp_rw [OMA.partial_3, Int.cast_sum, sum_mul]
  rw [sum_comm (s := G.edgeSet.toFinite.toFinset.powerset)]
  congr 1
  apply sum_congr rfl
  intro c _
  let M := monoGraph G c
  have hm : M.edgeSet.toFinite.toFinset ∈ G.edgeSet.toFinite.toFinset.powerset := by
    apply mem_powerset.mpr
    intro e
    induction e using Sym2.ind with
    | _ v w =>
      simp only [Set.Finite.mem_toFinset, mem_edgeSet]
      exact fun h => h.1
  rw [sum_eq_single_of_mem _ hm]
  · simp [M]
  · intro B _ hn
    simp [M] at hn
    simp [hn]
