import OMAStatements.S_rich_neighbour_five_edge_colouring_subcubic
import Mathlib
-- ID: rich-neighbour-five-edge-colouring-subcubic
-- UTC: 2026-12-22T19:46:30Z
-- SHA: 2650fdc9f908f49f7f2ffe2b8d478de5c914bf9a
-- Model: GPT-6
-- Missing: the degree-three case. The greedy criterion alone can fail
-- when each edge already has four ordinary neighbours.
open OMA.S_rich_neighbour_five_edge_colouring_subcubic Finset
variable {V E : Type} [Finite E] (ends : E → V × V)

theorem OMA.partial_1 (R : E → Prop)
    (dom : ∀ e, (∃ f, EdgeAdj ends e f) → ∃ f, EdgeAdj ends e f ∧ R f)
    (peel : ∀ s : Finset E, s.Nonempty → ∃ e ∈ s, ∃ t : Finset E, t.card ≤ 4 ∧
      ∀ f ∈ s, e ≠ f → (EdgeAdj ends e f ∨
        ∃ g, R g ∧ EdgeAdj ends g e ∧ EdgeAdj ends g f) → f ∈ t) :
    ∃ colour : E → Fin 5,
      (∀ e f, EdgeAdj ends e f → colour e ≠ colour f) ∧
      (∀ e, (∃ f, EdgeAdj ends e f) →
        ∃ f, EdgeAdj ends e f ∧ Rich ends colour f) := by
  classical
  let := Fintype.ofFinite E
  let C := fun e f => EdgeAdj ends e f ∨ ∃ g, R g ∧ EdgeAdj ends g e ∧ EdgeAdj ends g f
  have sym : ∀ e f, C e f → C f e := by
    rintro e f (⟨hne,v,he,hf⟩ | ⟨g,hg,he,hf⟩)
    · exact Or.inl ⟨hne.symm,v,hf,he⟩
    · exact Or.inr ⟨g,hg,hf,he⟩
  have aux (s : Finset E) : ∃ c : E → Fin 5,
      ∀ e ∈ s, ∀ f ∈ s, e ≠ f → C e f → c e ≠ c f := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨e,he,t,ht,hcov⟩ := peel s hs
        obtain ⟨c,hc⟩ := ih _ (erase_ssubset he)
        obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
          (show (t.image c).card < (univ : Finset (Fin 5)).card by
            simpa using lt_of_le_of_lt (card_image_le.trans ht) (by decide : 4 < 5))
        have fresh (f) (hf : f ∈ s) (h : e ≠ f) (q : C e f) : a ≠ c f :=
          fun eq => ha (mem_image.mpr ⟨f,hcov f hf h q,eq.symm⟩)
        refine ⟨Function.update c e a, ?_⟩
        intro i hi j hj hij q
        by_cases h : i = e
        · subst i
          simpa [Function.update, Ne.symm hij] using fresh j hj hij q
        by_cases k : j = e
        · subst j
          simpa [Function.update, h] using (fresh i hi hij.symm (sym _ _ q)).symm
        simpa [Function.update, h,k] using
          hc i (mem_erase.mpr ⟨h,hi⟩) j (mem_erase.mpr ⟨k,hj⟩) hij q
      · exact ⟨fun _ => 0, fun i hi => (hs ⟨i,hi⟩).elim⟩
  obtain ⟨c,hc⟩ := aux univ
  refine ⟨c,fun e f h => hc e (mem_univ _) f (mem_univ _) h.1 (.inl h), ?_⟩
  intro e he
  obtain ⟨g,hg,hr⟩ := dom e he
  exact ⟨g,hg,fun i j hi hj h => hc i (mem_univ _) j (mem_univ _) h (.inr ⟨g,hr,hi,hj⟩)⟩

theorem OMA.partial_2
    (deg : ∀ v : V, Nat.card {e : E // (ends e).1 = v ∨ (ends e).2 = v} ≤ 2) :
    ∃ colour : E → Fin 5,
      (∀ e f, EdgeAdj ends e f → colour e ≠ colour f) ∧
      (∀ e, (∃ f, EdgeAdj ends e f) →
        ∃ f, EdgeAdj ends e f ∧ Rich ends colour f) := by
  classical
  let := Fintype.ofFinite E
  let I := fun v => univ.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v)
  have hi (v) : (I v).card ≤ 2 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, I] using deg v
  let N := fun e => univ.filter (EdgeAdj ends e)
  have mem (e f) : f ∈ N e ↔ EdgeAdj ends e f := by simp [N]
  have sym {e f} (h : EdgeAdj ends e f) : EdgeAdj ends f e := by
    obtain ⟨hne,v,he,hf⟩ := h
    exact ⟨hne.symm,v,hf,he⟩
  have hn (e) : (N e).card ≤ 2 := by
    have sub : N e ⊆ (I (ends e).1).erase e ∪ (I (ends e).2).erase e := by
      intro f hf
      obtain ⟨hne,v,hv,hf'⟩ := (mem e f).mp hf
      have h : f ∈ (I v).erase e :=
        mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨mem_univ _,hf'⟩⟩
      rcases hv with rfl | rfl
      · exact mem_union_left _ h
      · exact mem_union_right _ h
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [card_erase_of_mem (show e ∈ I (ends e).1 by simp [I]),
        card_erase_of_mem (show e ∈ I (ends e).2 by simp [I])]
    have := hi (ends e).1
    have := hi (ends e).2
    omega
  apply OMA.partial_1 ends (fun _ => True)
  · rintro e ⟨f,h⟩
    exact ⟨f,h,trivial⟩
  rintro s ⟨e,he⟩
  let B := fun g => insert g ((N g).erase e)
  refine ⟨e,he,(N e).biUnion B, ?_, ?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_card_nsmul (N e) (fun g => (B g).card) 2 ?_).trans
    · simpa [smul_eq_mul] using Nat.mul_le_mul_right 2 (hn e)
    intro g hg
    apply (card_insert_le _ _).trans
    rw [card_erase_of_mem ((mem g e).mpr (sym ((mem e g).mp hg)))]
    have := hn g
    omega
  · rintro f _ hne (h | ⟨g,_,hg,hf⟩)
    · exact mem_biUnion.mpr ⟨f,(mem e f).mpr h,mem_insert_self ..⟩
    · exact mem_biUnion.mpr ⟨g,(mem e g).mpr (sym hg),
        mem_insert_of_mem (mem_erase.mpr ⟨hne.symm,(mem g f).mpr hf⟩)⟩
