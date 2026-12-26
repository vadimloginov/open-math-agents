import OMAStatements.S_arxiv_2608_03281
import Mathlib

-- ID: arxiv-2608.03281
-- UTC: 2026-12-26T15:29:02Z
-- SHA: 8ad93e29e66537994d1f9975ded15e1802e7fa0a
-- Model: GPT-6

open OMA.S_arxiv_2608_03281 YoungDiagram

-- A lattice word forces each entry to be at most its row number.
theorem OMA.partial_1 {a b c : YoungDiagram} {T : Filling c a}
    (h : IsLittlewoodRichardsonTableau b T) (x : SkewBox c a) :
    (T x).val ≤ x.val.1 := by
  classical
  suffices ∀ i : ℕ, ∀ y, (T y).val = i → i ≤ y.val.1 from this _ x rfl
  intro i
  induction i with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ i ih =>
    intro y hy
    have hp : 0 < prefixCount T y (i+1) := by
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr ⟨rfl, le_rfl⟩, hy⟩⟩
    have hq := lt_of_lt_of_le hp (h.2.2.2 y i (hy ▸ (T y).isLt))
    unfold prefixCount at hq
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hq
    obtain ⟨_,hr,he⟩ := Finset.mem_filter.mp hz
    rcases hr with hr | ⟨hr, hc⟩
    · exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih z he) hr)
    rcases hc.eq_or_lt with heq | hlt
    · have hzy : z = y := Subtype.ext (Prod.ext hr heq.symm)
      subst z
      omega
    · have := Fin.le_def.mp (h.1 y z hr.symm hlt)
      omega

-- Equal entries occupy distinct columns, each reaching the corresponding row of c.
theorem OMA.partial_2 {a b c : YoungDiagram} (hp : 0 < lr a b c) :
    a ≤ c ∧ b ≤ c := by
  classical
  unfold lr at hp
  split at hp
  case isFalse => omega
  rename_i h
  obtain ⟨T,ht⟩ := Finset.card_pos.mp hp
  have H := (Finset.mem_filter.mp ht).2
  refine ⟨h.1, ?_⟩
  rintro ⟨i,j⟩ hij
  have hi : i < c.card := by
    have hu := mem_iff_lt_colLen.mp hij
    rw [colLen_eq_card] at hu
    exact hu.trans_le ((Finset.card_le_card (Finset.filter_subset _ b.cells)).trans
      ((Nat.le_add_left _ a.card).trans h.2.le))
  let k : Fin c.card := ⟨i,hi⟩
  apply mem_iff_lt_rowLen.mpr
  apply (mem_iff_lt_rowLen.mp hij).trans_le
  change b.rowLen k.val ≤ _
  rw [← H.2.2.1 k, ← Finset.card_range (c.rowLen i)]
  apply Finset.card_le_card_of_injOn (fun x : SkewBox c a => x.val.2)
  · intro x hx
    have he := (Finset.mem_filter.mp hx).2
    have hu := OMA.partial_1 H x
    rw [he] at hu
    exact Finset.mem_range.mpr (mem_iff_lt_rowLen.mp
      (c.up_left_mem hu le_rfl (Finset.mem_sdiff.mp x.property).1))
  · intro x hx y hy he
    have htxy := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    rcases lt_trichotomy x.val.1 y.val.1 with hlt | heq | hgt
    · exact False.elim ((H.2.1 x y he hlt).ne htxy)
    · exact Subtype.ext (Prod.ext heq he)
    · exact False.elim ((H.2.1 y x he.symm hgt).ne htxy.symm)

-- A single row gives a positive competitor of every size.
-- It remains to compare a with b, prove the corner condition and uniqueness.
theorem OMA.partial_3 {n : ℕ} {a b c : YoungDiagram} (h : IsMaximizer n a b c) :
    a ≤ c ∧ b ≤ c := by
  classical
  let r : YoungDiagram := ⟨{0} ×ˢ Finset.range n, by
    rintro ⟨i,j⟩ ⟨k,l⟩ hle hm
    obtain ⟨hik,hjl⟩ := Prod.mk_le_mk.mp hle
    simp at hm ⊢
    omega⟩
  have hc : r.card = n := by simp [YoungDiagram.card, r]
  have hb : (⊥ : YoungDiagram).card = 0 := rfl
  apply OMA.partial_2
  apply lt_of_lt_of_le _ (h.2 ⊥ r r (by simp [Eligible, hb, hc]))
  unfold lr
  rw [if_pos (by simp [hb])]
  have hx (x : SkewBox r ⊥) : x.val.1 = 0 ∧ x.val.2 < n := by
    simpa only [r, Finset.mem_product, Finset.mem_singleton, Finset.mem_range] using (Finset.mem_sdiff.mp x.property).1
  let T : Filling r ⊥ := fun x => ⟨0, by rw [hc]; exact Nat.zero_lt_of_lt (hx x).2⟩
  refine Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  refine ⟨fun x y _ _ => Fin.le_def.mpr le_rfl, ?_, ?_, ?_⟩
  · intro x y _ hlt
    rw [(hx x).1, (hx y).1] at hlt
    exact False.elim (lt_irrefl _ hlt)
  · intro i
    rw [rowLen_eq_card]
    by_cases hi : i.val = 0
    · have ht (x : SkewBox r ⊥) : T x = i := Fin.ext hi.symm
      have hr : r.row i.val = r.cells := by
        apply Finset.filter_true_of_mem
        intro x hmem
        simp only [r, Finset.mem_product, Finset.mem_singleton] at hmem
        exact hmem.1.trans hi.symm
      rw [hr]
      simp [ht, SkewBox]
    · have ht (x : SkewBox r ⊥) : T x ≠ i := fun e => hi (congrArg Fin.val e.symm)
      have hr : r.row i.val = ∅ := by
        apply Finset.filter_false_of_mem
        intro x hmem
        simp only [r, Finset.mem_product, Finset.mem_singleton] at hmem
        exact fun e => hi (e.symm.trans hmem.1)
      simp [ht, hr]
  · intro last i _
    simp [prefixCount, T]
