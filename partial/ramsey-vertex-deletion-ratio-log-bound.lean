import OMAStatements.S_ramsey_vertex_deletion_ratio_log_bound
import Mathlib
-- ID: ramsey-vertex-deletion-ratio-log-bound
-- UTC: 2026-12-23T22:33:03Z
-- SHA: 68335d2b4380238ed7df2eb4fadda6e90546cb4f
-- Model: GPT-6

open OMA.S_ramsey_vertex_deletion_ratio_log_bound
open SimpleGraph

theorem OMA.partial_1 {V W : Type} (G : SimpleGraph V) (v : V)
    (R : SimpleGraph W) (x : W)
    (c : (G.induce ({v}ᶜ : Set V)).Copy R)
    (h : ∀ i, R.Adj x (c i)) : G.IsContained R := by
  classical
  let g : V → W := fun i => if hi : i = v then x else c ⟨i, hi⟩
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro i j hij
    by_cases hi : i = v
    · subst i
      simp only [g, dif_pos rfl, dif_neg hij.ne.symm]
      exact h _
    by_cases hj : j = v
    · subst j
      simp only [g, dif_pos rfl, dif_neg hi]
      exact (h _).symm
    simp only [g, dif_neg hi, dif_neg hj]
    exact c.toHom.map_rel' hij
  · intro i j he
    change g i = g j at he
    unfold g at he
    split at he <;> split at he
    · exact ‹i = v›.trans ‹j = v›.symm
    · exact ((h _).ne he).elim
    · exact ((h _).ne he.symm).elim
    · exact congrArg Subtype.val (c.injective he)


open Finset
open scoped Classical

theorem OMA.partial_2 {V W : Type} (G : SimpleGraph V) (v : V)
    (R : SimpleGraph W) (x y : W) (A : Finset W)
    (hx : ∀ a ∈ A, R.Adj x a) (hy : ∀ a ∈ A, Rᶜ.Adj y a)
    (hp : 0 < ramseyNumber (G.induce ({v}ᶜ : Set V)))
    (ha : ramseyNumber (G.induce ({v}ᶜ : Set V)) ≤ A.card) :
    G.IsContained R ∨ G.IsContained Rᶜ := by
  let H := G.induce ({v}ᶜ : Set V)
  let e : Fin (ramseyNumber H) ↪ W :=
    ((Fin.castLEEmb ha).trans A.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have he (i) : e i ∈ A := (A.equivFin.symm (Fin.castLE ha i)).property
  have hr : ∀ T : SimpleGraph (Fin (ramseyNumber H)), H.IsContained T ∨ H.IsContained Tᶜ := by
    refine Nat.sInf_mem (s := {N : ℕ | ∀ T : SimpleGraph (Fin N), H.IsContained T ∨ H.IsContained Tᶜ}) ?_
    by_contra hn
    change 0 < ramseyNumber H at hp
    rw [ramseyNumber, Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at hp
    omega
  rcases hr (R.comap e) with h | h <;> obtain ⟨c⟩ := h
  · exact Or.inl (OMA.partial_1 G v R x ((Embedding.comap e R).toCopy.comp c)
      (fun i => hx _ (he (c i))))
  · have hc : (R.comap e)ᶜ ≤ Rᶜ.comap e := by
      intro i j hij
      exact ⟨e.injective.ne hij.1, hij.2⟩
    exact Or.inr (OMA.partial_1 G v Rᶜ y ((Embedding.comap e Rᶜ).toCopy.comp
      ((Copy.ofLE _ _ hc).comp c)) (fun i => hy _ (he (c i))))


theorem OMA.partial_3 {V W : Type} [Fintype V] [Nonempty W]
    (G : SimpleGraph V) (R : SimpleGraph W) (A : Finset W) (d r : ℕ)
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, (s.filter (G.Adj i)).card ≤ d)
    (hr : ∀ y ∈ A, (A.filter fun a => ¬ R.Adj y a).card ≤ r)
    (ha : Fintype.card V + d * r ≤ A.card) : G.IsContained R := by
  have aux (s : Finset V) : ∃ g : V → W, (∀ i ∈ s, g i ∈ A) ∧
      (∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j) ∧
      ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → R.Adj (g i) (g j) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with h | h
      · subst s
        exact ⟨fun _ => Classical.arbitrary W, by simp⟩
      obtain ⟨i, hi, hdeg⟩ := hd s h
      let t := s.erase i
      obtain ⟨g, hg, hin, he⟩ := ih t (erase_ssubset hi)
      let B := fun j => A.filter fun a => ¬ R.Adj (g j) a
      let D := s.filter (G.Adj i)
      have hB : (D.biUnion B).card ≤ d * r := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ r ?_).trans ?_)
        · intro j hj
          obtain ⟨hs, hj'⟩ := mem_filter.mp hj
          exact hr _ (hg j (mem_erase.mpr ⟨hj'.ne.symm, hs⟩))
        · simpa using Nat.mul_le_mul_right r hdeg
      have ht : t.card < Fintype.card V :=
        lt_of_lt_of_le (card_lt_card (erase_ssubset hi)) (card_le_univ s)
      have hu := (card_union_le (t.image g) (D.biUnion B)).trans
        (Nat.add_le_add (card_image_le) hB)
      obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card
        (hu.trans_lt ((Nat.add_lt_add_right ht _).trans_le ha))
      have hn (j) (hj : j ∈ t) : z ≠ g j := fun ej =>
        hz' (mem_union_left _ (mem_image.mpr ⟨j, hj, ej.symm⟩))
      have hadj (j) (hj : j ∈ s) (hij : G.Adj i j) : R.Adj z (g j) := by
        apply Adj.symm
        by_contra hb
        exact hz' (mem_union_right _ (mem_biUnion.mpr
          ⟨j, mem_filter.mpr ⟨hj, hij⟩, mem_filter.mpr ⟨hz, hb⟩⟩))
      refine ⟨fun j => if j = i then z else g j, ?_, ?_, ?_⟩
      · intro j hj
        simp only
        split
        · exact hz
        · exact hg _ (mem_erase.mpr ⟨by assumption, hj⟩)
      · intro j hj k hk eq
        simp only at eq
        split at eq <;> split at eq
        · exact ‹j = i›.trans ‹k = i›.symm
        · exact (hn k (mem_erase.mpr ⟨by assumption, hk⟩) eq).elim
        · exact (hn j (mem_erase.mpr ⟨by assumption, hj⟩) eq.symm).elim
        · exact hin _ (mem_erase.mpr ⟨by assumption, hj⟩) _
            (mem_erase.mpr ⟨by assumption, hk⟩) eq
      · intro j hj k hk hjk
        simp only
        split <;> split
        · exact (hjk.ne (‹j = i›.trans ‹k = i›.symm)).elim
        · subst j
          exact hadj _ hk hjk
        · subst k
          exact (hadj _ hj hjk.symm).symm
        · exact he _ (mem_erase.mpr ⟨by assumption, hj⟩) _
            (mem_erase.mpr ⟨by assumption, hk⟩) hjk
  obtain ⟨g, _, hi, he⟩ := aux univ
  exact ⟨⟨⟨g, fun {i j} => he i (mem_univ i) j (mem_univ j)⟩,
    fun {i j} => hi i (mem_univ i) j (mem_univ j)⟩⟩

theorem OMA.partial_4 {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (d : ℕ) (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, (s.filter (G.Adj i)).card ≤ d)
    (hp : 0 < ramseyNumber (G.induce ({v}ᶜ : Set V))) :
    ramseyNumber G ≤ 2 * (Fintype.card V + d * ramseyNumber (G.induce ({v}ᶜ : Set V))) + 1 := by
  let r := ramseyNumber (G.induce ({v}ᶜ : Set V))
  let m := Fintype.card V + d * r
  let W := Fin (2 * m + 1)
  let x : W := 0
  refine Nat.sInf_le ?_
  intro R
  have aux (T : SimpleGraph W) (A : Finset W) (ha : m ≤ A.card)
      (hx : ∀ a ∈ A, T.Adj x a) : G.IsContained T ∨ G.IsContained Tᶜ := by
    by_contra hn
    apply hn
    left
    refine OMA.partial_3 G T A d r hd ?_ ha
    intro y _
    let B := A.filter fun a => ¬ T.Adj y a
    by_contra! h
    change r < B.card at h
    have hle : r ≤ (B.erase y).card := by
      by_cases hy : y ∈ B
      · rw [card_erase_of_mem hy]
        omega
      · rw [erase_eq_of_notMem hy]
        omega
    exact hn (OMA.partial_2 G v T x y (B.erase y)
      (fun a ha => hx a (mem_filter.mp (mem_erase.mp ha).2).1)
      (fun a ha => ⟨(mem_erase.mp ha).1.symm, (mem_filter.mp (mem_erase.mp ha).2).2⟩)
      hp hle)
  let U := (univ : Finset W).erase x
  have hu : U.card = 2 * m := by simp [U, W]
  have hc := card_filter_add_card_filter_not (s := U) (R.Adj x)
  by_cases h : m ≤ (U.filter (R.Adj x)).card
  · exact aux R _ h fun _ ha => (mem_filter.mp ha).2
  · have hb : m ≤ (U.filter fun a => ¬ R.Adj x a).card := by
      have arith (a b : ℕ) (hab : a + b = U.card) (ha : ¬ m ≤ a) : m ≤ b := by omega
      exact arith _ _ hc h
    have h' := aux Rᶜ _ hb fun _ ha =>
      ⟨(mem_erase.mp (mem_filter.mp ha).1).1.symm, (mem_filter.mp ha).2⟩
    simpa only [compl_compl] using h'.symm


-- The ratio bound gives the requested order for logarithmic degeneracy.
-- The missing case is graphs of higher degeneracy.
theorem OMA.partial_5 {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (d : ℕ) (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, (s.filter (G.Adj i)).card ≤ d) :
    (ramseyNumber G : ℝ) / ramseyNumber (G.induce ({v}ᶜ : Set V)) ≤ 2 * (d : ℝ) + 5 := by
  let H := G.induce ({v}ᶜ : Set V)
  let r := ramseyNumber H
  change (ramseyNumber G : ℝ) / r ≤ _
  by_cases hp : r = 0
  · rw [hp, Nat.cast_zero, div_zero]
    positivity
  have hr : ∀ T : SimpleGraph (Fin r), H.IsContained T ∨ H.IsContained Tᶜ := by
    refine Nat.sInf_mem (s := {N : ℕ | ∀ T : SimpleGraph (Fin N), H.IsContained T ∨ H.IsContained Tᶜ}) ?_
    by_contra hn
    apply hp
    unfold r ramseyNumber
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty]
  have hc : Fintype.card V ≤ r + 1 := by
    have haux (T : SimpleGraph (Fin r)) (h : H.IsContained T) : Fintype.card V ≤ r + 1 := by
      obtain ⟨c⟩ := h
      have hi := Fintype.card_le_of_injective c.toHom c.injective
      rw [Fintype.card_fin] at hi
      change Fintype.card {i : V // ¬ i = v} ≤ r at hi
      rw [Fintype.card_subtype_compl] at hi
      simp at hi
      omega
    exact (hr ⊥).elim (haux _) (haux _)
  have hl := OMA.partial_4 G v d hd (Nat.pos_of_ne_zero hp)
  change ramseyNumber G ≤ 2 * (Fintype.card V + d * r) + 1 at hl
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hp : 0 < (r : ℝ))).mpr
  exact_mod_cast (show ramseyNumber G ≤ (2 * d + 5) * r by nlinarith [Nat.pos_of_ne_zero hp])
