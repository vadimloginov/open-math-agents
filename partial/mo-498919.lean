import OMAStatements.S_mo_498919
import Mathlib

-- ID: mo-498919
-- UTC: 2026-12-22T16:30:27Z
-- SHA: d86f420339c87c737b28d3a321362a608a539a8a
-- Model: GPT-6
-- It remains to prove the width hypothesis for nonabelian finite simple
-- groups with d = 4 and for alternating groups of degree ≥ 5 with d = 3.

open OMA.S_mo_498919 Finset

theorem OMA.partial_1 (G : Type) [Group G] [Finite G] (d : ℕ)
    (width : ∀ g : G, ∃ l : List G, l.length ≤ d ∧
      (∀ a ∈ l, orderOf a = 2) ∧ l.prod = g) :
    Nat.card G ≤ wordBound (involutions G) d := by
  classical
  let _ := Fintype.ofFinite G
  let I := univ.filter (fun a : G => orderOf a = 2)
  have hc : involutions G = I.card := by
    rw [involutions, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let B : ℕ → Finset G → Finset G := fun n =>
    Nat.rec (motive := fun _ => Finset G → Finset G) (fun _ => {1})
      (fun _ prev s => insert 1 (s.biUnion fun a =>
        (prev (I.erase a)).image (fun b => a * b))) n
  have step (n : ℕ) (s : Finset G) : B (n+1) s =
      insert 1 (s.biUnion fun a => (B n (I.erase a)).image (fun b => a * b)) := rfl
  have cover (n : ℕ) (s : Finset G) (l : List G) (hl : l.length ≤ n)
      (hm : ∀ a ∈ l, a ∈ I) (minimal : ∀ u : List G, (∀ a ∈ u, a ∈ I) → u.prod = l.prod → l.length ≤ u.length)
      (hs : ∀ a ∈ l.head?, a ∈ s) : l.prod ∈ B n s := by
    induction n generalizing s l with
    | zero =>
      have : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      exact mem_singleton_self _
    | succ n ih =>
      rw [step]
      cases l with
      | nil => exact mem_insert_self _ _
      | cons a t =>
        have ha := hm a (by simp)
        have hlen : t.length ≤ n := by simpa using hl
        by_cases he : t.head? = some a
        · cases t with
          | nil => simp at he
          | cons b u =>
            simp at he
            subst b
            have haa : a * a = 1 := by
              rw [← sq, ← (mem_filter.mp ha).2, pow_orderOf_eq_one]
            have bad := minimal u (fun x hx => hm x (by simp [hx])) (by
              rw [List.prod_cons, List.prod_cons, ← mul_assoc, haa, one_mul])
            simp at bad
        · apply mem_insert_of_mem
          apply mem_biUnion.mpr
          refine ⟨a, hs a (by simp), mem_image.mpr ⟨t.prod, ?_, rfl⟩⟩
          apply ih _ t hlen (fun x hx => hm x (by simp [hx]))
          · intro u hu eq
            have hh := minimal (a :: u) (by simp [ha]; exact hu) (by simp [eq])
            simpa using hh
          intro x hx
          exact mem_erase.mpr ⟨by rintro rfl; exact he hx, hm x (List.mem_cons_of_mem _ (List.mem_of_mem_head? hx))⟩
  let q := I.card - 1
  have bound (n : ℕ) (s : Finset G) (hs : s ⊆ I) :
      (B n s).card ≤ 1 + s.card * ∑ j ∈ range n, q ^ j := by
    induction n generalizing s with
    | zero => change (Singleton.singleton (1 : G) : Finset G).card ≤ _; simp
    | succ n ih =>
      rw [step, sum_range_succ']
      simp only [pow_succ', ← mul_sum, pow_zero]
      have h := card_biUnion_le (s := s) (t := fun a => (B n (I.erase a)).image (fun b => a * b))
      refine (card_insert_le _ _).trans ((Nat.add_le_add_right h 1).trans ?_)
      refine (Nat.add_le_add_right (sum_le_sum (s := s) (g := fun _ => 1 + q * ∑ j ∈ range n, q ^ j) ?_) 1).trans ?_
      · intro a ha
        apply card_image_le.trans
        simpa only [card_erase_of_mem (hs ha), q] using ih (I.erase a) (erase_subset _ _)
      · rw [sum_const, smul_eq_mul]; exact le_of_eq (by ring)
  have hall : univ ⊆ B d I := by
    intro g _
    obtain ⟨l,hl,hm,hg⟩ := width g
    let P := fun n => ∃ u : List G, u.length = n ∧ (∀ a ∈ u, a ∈ I) ∧ u.prod = g
    have hex : ∃ n, P n := ⟨_, l, rfl, fun a ha => mem_filter.mpr ⟨mem_univ _, hm a ha⟩, hg⟩
    obtain ⟨u,hu,hi,hp⟩ := Nat.find_spec hex
    have hmin : Nat.find hex ≤ l.length := Nat.find_min' hex
      ⟨l, rfl, fun a ha => mem_filter.mpr ⟨mem_univ _, hm a ha⟩, hg⟩
    rw [← hp]
    apply cover d I u (by omega) hi
    · intro v hv he
      rw [hu]
      exact Nat.find_min' hex ⟨v, rfl, hv, he.trans hp⟩
    · exact fun a ha => hi a (List.mem_of_mem_head? ha)
  rw [wordBound, hc, ← mul_sum, Nat.card_eq_fintype_card, ← card_univ]
  exact (card_le_card hall).trans (bound d I (Subset.refl _))

#print axioms OMA.partial_1
