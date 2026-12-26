import OMAStatements.S_arxiv_2511_18952
import Mathlib
-- ID: arxiv-2511.18952
-- UTC: 2026-12-26T14:06:37Z
-- SHA: 6388c558a04068928b02dc6f9977bad27ec35e4f
-- Model: unknown
-- This constructs one spanning arborescence. Packing k of them while
-- reserving a sufficiently large branching remains open here.

open OMA.S_arxiv_2511_18952 Finset

set_option maxHeartbeats 1500000 in
theorem OMA.partial_1 {n e a : ℕ} (G : MixedGraph n e a) (hn : 2 ≤ n)
    (D : Links e a)
    (pair : ∀ X Y : Finset (Fin n), X.Nonempty → Y.Nonempty → Disjoint X Y →
      ∃ i ∈ D, ∃ b : Fin e → Bool, ∃ Z ∈ ({X,Y} : Finset (Finset (Fin n))),
        (direction G b i).1 ∉ Z ∧ (direction G b i).2 ∈ Z) :
    ∃ F ⊆ D, spanningTree G F := by
  classical
  let closed := fun X : Finset (Fin n) => ∀ i ∈ D, ∀ b : Fin e → Bool,
    (direction G b i).2 ∈ X → (direction G b i).1 ∈ X
  let C := univ.filter fun X : Finset (Fin n) => X.Nonempty ∧ closed X
  have hc : C.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ⟨⟨⟨0, by omega⟩, mem_univ _⟩, ?_⟩⟩⟩
    exact fun _ _ _ _ => mem_univ _
  obtain ⟨M, hM, hmin⟩ := exists_min_image C card hc
  obtain ⟨⟨r, hr⟩, cm⟩ := (mem_filter.mp hM).2
  have root : ∀ X : Finset (Fin n), X.Nonempty → closed X → r ∈ X := by
    intro X hx cx
    have nd : ¬ Disjoint M X := by
      intro hd
      obtain ⟨i, hi, b, Z, hz, ho, hin⟩ := pair M X ⟨r, hr⟩ hx hd
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ho (cm i hi b hin)
      · exact ho (cx i hi b hin)
    have h : M ∩ X ∈ C := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · obtain ⟨x, h, h'⟩ := not_disjoint_iff.mp nd
        exact ⟨x, mem_inter.mpr ⟨h,h'⟩⟩
      · intro i hi b hb
        exact mem_inter.mpr ⟨cm i hi b (mem_inter.mp hb).1, cx i hi b (mem_inter.mp hb).2⟩
    have eq := eq_of_subset_of_card_le inter_subset_left (hmin _ h)
    exact (mem_inter.mp (show r ∈ M ∩ X from eq.symm ▸ hr)).2
  let good := fun S : Finset (Fin n) => r ∈ S ∧
    ∃ F ⊆ D, ∃ b : Fin e → Bool, ∃ t : Fin n → ℕ,
      F.card + 1 = S.card ∧
      (∀ x ∈ S, t x < S.card) ∧
      (∀ i ∈ F, (direction G b i).1 ∈ S ∧ (direction G b i).2 ∈ S ∧
        t (direction G b i).1 < t (direction G b i).2) ∧
      Set.InjOn (fun i => (direction G b i).2) ↑F
  have hg : (univ.filter good).Nonempty := by
    refine ⟨{r}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self _, ∅, empty_subset _, fun _ => false, fun _ => 0, ?_⟩⟩
    simp
  obtain ⟨S, hs, hmax⟩ := exists_max_image _ card hg
  obtain ⟨rs,F,hf,b,t,hcard,ht,he,hinj⟩ := (mem_filter.mp hs).2
  have full : S = univ := by
    by_contra h
    have nex : Sᶜ.Nonempty := by
      by_contra! hh
      exact h (by simpa using hh)
    have nc : ¬ closed Sᶜ := fun hcl => (mem_compl.mp (root _ nex hcl)) rs
    unfold closed at nc
    push Not at nc
    obtain ⟨i, hi, b', hy, hx⟩ := nc
    simp only [mem_compl, not_not] at hx hy
    let y := (direction G b' i).2
    have ni : i ∉ F := by
      intro hif
      apply hy
      obtain ⟨u,v,_⟩ := he i hif
      cases i with
      | inr j => exact v
      | inl j =>
        simp only [direction] at u v ⊢
        split at u <;> split at v <;> split <;> simp_all only [Prod.fst_swap, Prod.snd_swap]
    let B := fun j : Fin e => if Sum.inl j = i then b' j else b j
    have bi : direction G B i = direction G b' i := by
      cases i <;> simp [direction, B]
    have bo : ∀ j ∈ F, direction G B j = direction G b j := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      cases j <;> simp [direction, B, ne]
    let T := fun x => if x = y then S.card else t x
    have toS : ∀ x ∈ S, T x = t x := by
      intro x hxs
      exact if_neg (by rintro rfl; contradiction)
    have cs := card_insert_of_notMem (show y ∉ S from hy)
    suffices good (insert y S) by
      have := hmax _ (mem_filter.mpr ⟨mem_univ _, this⟩)
      omega
    refine ⟨mem_insert_of_mem rs, insert i F, insert_subset hi hf, B, T, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem ni, cs, hcard]
    · intro x hxx
      rw [cs]
      rcases mem_insert.mp hxx with rfl | hxs
      · simp [T]
      · rw [toS x hxs]
        exact Nat.lt_succ_of_lt (ht x hxs)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [bi, toS _ hx]
        exact ⟨mem_insert_of_mem hx, mem_insert_self _ _, by simpa [T,y] using ht _ hx⟩
      · obtain ⟨u,v,w⟩ := he j hj
        rw [bo j hj, toS _ u, toS _ v]
        exact ⟨mem_insert_of_mem u, mem_insert_of_mem v, w⟩
    · intro j hj l hl eq
      change (direction G B j).2 = (direction G B l).2 at eq
      rcases mem_insert.mp hj with rfl | hjF <;> rcases mem_insert.mp hl with rfl | hlF
      · rfl
      · rw [bi, bo l hlF] at eq
        exact (hy (eq.symm ▸ (he _ hlF).2.1)).elim
      · rw [bo j hjF, bi] at eq
        exact (hy (eq ▸ (he _ hjF).2.1)).elim
      · rw [bo j hjF, bo l hlF] at eq
        exact hinj hjF hlF eq
  rw [full, card_univ, Fintype.card_fin] at hcard
  refine ⟨F, hf, ⟨b, ?_, ?_⟩, by omega⟩
  · intro y
    apply card_le_one.mpr
    intro i hi j hj
    exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · have step : ∀ x y, follows G b F x y → t x < t y := by
      rintro x y ⟨i,hi,eq⟩
      simpa [eq] using (he i hi).2.2
    have path : ∀ x y, Relation.TransGen (follows G b F) x y → t x < t y := by
      intro x y p
      induction p with
      | single h => exact step _ _ h
      | tail _ h ih => exact lt_trans ih (step _ _ h)
    exact fun x p => (lt_irrefl _) (path x x p)

theorem OMA.partial_2 {n e a k d : ℕ} (G : MixedGraph n e a) (hn : 2 ≤ n)
    (cut : ∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
        (k * d + (d - 1)) * (parts.card - 1) < d * crossing G parts) :
    ∃ F, spanningTree G F := by
  classical
  suffices ∃ F ⊆ univ, spanningTree G F by
    obtain ⟨F, _, hF⟩ := this
    exact ⟨F,hF⟩
  apply OMA.partial_1 G hn
  intro X Y hx hy hd
  have ne : X ≠ Y := by
    rintro rfl
    obtain ⟨x,hx⟩ := hx
    exact disjoint_left.mp hd hx hx
  have sub : subpartition {X,Y} := by
    constructor
    · simp [hx,hy]
    · simp only [mem_insert, mem_singleton]
      rintro _ (rfl|rfl) _ (rfl|rfl) h <;> first | contradiction | exact hd | exact hd.symm
  have pos := cut {X,Y} sub (by simp [ne])
  by_contra no
  have zero : crossing G {X,Y} = 0 := by
    unfold crossing
    apply Nat.add_eq_zero_iff.mpr
    constructor
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨Z,hz,he⟩ := (mem_filter.mp hi).2
      by_cases h : (G.ends (.inl i)).1 ∈ Z
      · have out : (G.ends (.inl i)).2 ∉ Z := fun h' => he (propext (iff_of_true h h'))
        exact no ⟨.inl i, mem_univ _, fun _ => true, Z, hz, by simpa [direction] using out,
          by simpa [direction] using h⟩
      · have inn : (G.ends (.inl i)).2 ∈ Z := by
          by_contra h'
          exact he (propext (iff_of_false h h'))
        exact no ⟨.inl i, mem_univ _, fun _ => false, Z, hz, by simpa [direction] using h,
          by simpa [direction] using inn⟩
    · apply sum_eq_zero
      intro Z hz
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      exact no ⟨.inr i, mem_univ _, fun _ => false, Z, hz, (mem_filter.mp hi).2⟩
  simp [zero] at pos

theorem OMA.partial_3 {n e a d : ℕ} (G : MixedGraph n e a) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (cut : ∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
        (0 * d + (d - 1)) * (parts.card - 1) < d * crossing G parts) :
    ∃ (T : Fin 0 → Links e a) (F : Links e a),
        (∀ i, spanningTree G (T i)) ∧
        (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
        (∀ i, Disjoint (T i) F) ∧ branching G F ∧
        (d - 1) * (n - 1) < d * F.card ∧
        (¬ spanningTree G F → ∃ x, d ≤ componentSize G F x) := by
  obtain ⟨F,hF⟩ := OMA.partial_2 G hn cut
  refine ⟨Fin.elim0, F, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    hF.1, ?_, fun h => (h hF).elim⟩
  rw [hF.2]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

