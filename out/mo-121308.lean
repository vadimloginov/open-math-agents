import OMAStatements.S_mo_121308
import Mathlib
-- ID: mo-121308
-- UTC: 2026-12-21T04:37:53Z
-- SHA: 8b016ec84c73f2ff365beddaab3a05fd4b1cb8f5
-- Model: GPT-6

open Finset OMA.S_mo_121308
theorem OMA.solution : type_of% @OMA.S_mo_121308.main := by
  classical
  intro n f hn T X _ _ _ a x hx b hb P w
  have hw (i : Fin n) : 0 < w i := add_pos_of_pos_of_nonneg (dist_pos.mpr (hx i)) hb
  constructor
  · obtain ⟨m,_,h⟩ := univ.exists_min_image (fun i => energy P (P i))
      ⟨⟨0,by omega⟩,mem_univ _⟩
    exact ⟨m,fun i => h i (mem_univ _)⟩
  let S (D : Finset (Fin n)) := univ \ D
  have hs (D : Finset (Fin n)) (h : D.card ≤ f) : (S D).Nonempty := by
    obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (univ : Finset (Fin n)).card by simp; omega)
    exact ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩
  let ratio (t : Fin n × Fin n) := dist (P t.1) (P t.2) / (w t.1 + w t.2)
  have best (D : Finset (Fin n)) : ∃ c : ℝ, D.card ≤ f →
      compatible P w D c ∧ ∀ l, compatible P w D l → c ≤ l := by
    by_cases h : D.card ≤ f
    · obtain ⟨⟨i,j⟩,hij,hm⟩ := ((S D) ×ˢ (S D)).exists_max_image ratio
        ((hs D h).product (hs D h))
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      refine ⟨ratio (i,j),fun _ => ⟨?_,?_⟩⟩
      · intro r hr s ht
        apply (div_le_iff₀ (add_pos (hw r) (hw s))).mp
        exact hm (r,s) (mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hr⟩,
          mem_sdiff.mpr ⟨mem_univ _,ht⟩⟩)
      · intro l hl
        exact (div_le_iff₀ (add_pos (hw i) (hw j))).mpr
          (hl i (mem_sdiff.mp hi).2 j (mem_sdiff.mp hj).2)
    exact ⟨0,fun h' => (h h').elim⟩
  choose score hscore using best
  let F := (univ : Finset (Finset (Fin n))).filter fun D => D.card ≤ f
  obtain ⟨B,hB,hmin⟩ := F.exists_min_image score ⟨∅,by simp [F]⟩
  have hcard := (mem_filter.mp hB).2
  obtain ⟨j,hj,hjmin⟩ := (S B).exists_min_image w (hs B hcard)
  have hjB := (mem_sdiff.mp hj).2
  have hc := (hscore B hcard).1
  have opt (D : Finset (Fin n)) (hD : D.card ≤ f) (l : ℝ)
      (hl : compatible P w D l) : score B ≤ l :=
    (hmin D (mem_filter.mpr ⟨mem_univ _,hD⟩)).trans ((hscore D hD).2 l hl)
  refine ⟨B,j,score B,⟨hcard,hjB,fun i hi => hjmin i (mem_sdiff.mpr
    ⟨mem_univ _,hi⟩),hc,opt⟩,fun _ h => h j,?_,?_⟩
  · intro ε k hk Q
    obtain ⟨r,_,hr⟩ := univ.exists_min_image (fun i => dist (P j) (Q i))
      ⟨⟨0,hk⟩,mem_univ _⟩
    refine ⟨r,fun i => hr i (mem_univ _),?_⟩
    intro hm y hy i hi
    linarith [hm i hi, dist_triangle y (P j) (Q r), dist_comm y (P j),
      dist_triangle (P j) y (Q i)]
  intro y L hL D hD hy
  have hl : score B ≤ L := by
    apply opt D hD
    intro r hr s ht
    rw [mul_add]
    exact (dist_triangle_right _ _ y).trans (add_le_add (hy r hr) (hy s ht))
  refine ⟨hl,?_⟩
  intro R hR
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt ((card_union_le B D).trans
      ((Nat.add_le_add hcard hD).trans_eq (two_mul f).symm)) hR)
  have hiR := (mem_filter.mp hi).2
  have hiB : i ∉ B := fun h => hi' (mem_union.mpr (.inl h))
  have hiD : i ∉ D := fun h => hi' (mem_union.mpr (.inr h))
  have hjR := (hjmin i (mem_sdiff.mpr ⟨mem_univ _,hiB⟩)).trans hiR
  have hpos : 0 ≤ score B := nonneg_of_mul_nonneg_left
    (dist_nonneg.trans (hc j hjB j hjB)) (add_pos (hw j) (hw j))
  have h1 := (dist_triangle (P j) (P i) y).trans
    (add_le_add ((hc j hjB i hiB).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hiR _) hpos))
      ((hy i hiD).trans (mul_le_mul_of_nonneg_left hiR hL)))
  have h2 : dist (P j) y ≤ 3 * L * R := by
    have hu := mul_le_mul hl (add_le_add_left hjR R)
      (add_nonneg (hw j).le ((hw i).le.trans hiR)) hL
    linarith
  exact ⟨h1,h2,fun t => (ContinuousMap.dist_apply_le_dist t).trans h2⟩
