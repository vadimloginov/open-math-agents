import OMAStatements.S_mo_218997
import Mathlib

-- ID: mo-218997
-- UTC: 2026-12-22T19:21:42Z
-- Source: 9f0ca6b3f642456d932df19048899356316b5697
-- Model: GPT-6

open OMA.S_mo_218997 Finset

-- Missing geometry: construct finite generic plane sections and simultaneous
-- specializations q of the sheets such that every sheet collides somewhere.
-- This sufficient condition gives c = 1/2 without requiring simple branching.
theorem OMA.partial_1 {n m k : ℕ} (X : Set (Proj n)) (Y : Set (Proj n × Proj m))
    (P : MvPolynomial (Cuts n) ℂ) (hp : P ≠ 0)
    (h : ∀ A : Cuts n → ℂ, MvPolynomial.eval A P ≠ 0 →
      ∃ (S : Finset (Proj n)) (q : Proj n → Fin k → Proj m),
        (∀ x, x ∈ S ↔ x ∈ X ∧ InPlane A x ∧ (fiber Y x).ncard < k) ∧
        (∀ x ∈ S, Set.range (q x) = fiber Y x) ∧
        ∀ i, ∃ x ∈ S, ∃ j, j ≠ i ∧ q x j = q x i) :
    BranchBound X Y k ((k : ℝ) / 2) := by
  classical
  refine ⟨P, hp, fun A ha => ?_⟩
  obtain ⟨S, q, hs, hq, hc⟩ := h A ha
  refine ⟨S, hs, ?_⟩
  let T := fun x => univ.filter (fun i => ∃ j, j ≠ i ∧ q x j = q x i)
  have cov : (univ : Finset (Fin k)) ⊆ S.biUnion T := by
    intro i _
    obtain ⟨x, hx, hi⟩ := hc i
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have bound : ∀ x ∈ S, (T x).card + 2 * (fiber Y x).ncard ≤ 2 * k := by
    intro x hx
    let B := univ.image (q x)
    have hb : (fiber Y x).ncard = B.card := by
      rw [← hq x hx, ← Set.image_univ]
      simp [B, ← Set.ncard_coe_finset]
    have he : k = ∑ b ∈ B, (univ.filter (fun i => q x i = b)).card := by
      simpa only [card_univ, Fintype.card_fin] using card_eq_sum_card_image (q x) univ
    have ht : (T x).card = ∑ b ∈ B, ((T x).filter (fun i => q x i = b)).card :=
      card_eq_sum_card_fiberwise (f := q x) (t := B) fun i _ =>
        mem_image_of_mem _ (mem_univ i)
    have hb2 : 2 * B.card = ∑ _b ∈ B, (2 : ℕ) := by simp [mul_comm]
    conv_rhs => rw [he, mul_sum]
    rw [hb, ht, hb2, ← sum_add_distrib]
    apply sum_le_sum
    intro b hmem
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    let U := univ.filter (fun j => q x j = b)
    let V := (T x).filter (fun j => q x j = b)
    change V.card + 2 ≤ 2 * U.card
    have sub : V ⊆ U := fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    have le := card_le_card sub
    by_cases hv : V.Nonempty
    · obtain ⟨j, hj⟩ := hv
      obtain ⟨hj', hjb⟩ := mem_filter.mp hj
      obtain ⟨l, hl, heq⟩ := (mem_filter.mp hj').2
      have hh : 1 < U.card := one_lt_card.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, heq.trans hjb⟩,
        j, sub hj, hl⟩
      omega
    · have hpos : 0 < U.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      rw [not_nonempty_iff_eq_empty.mp hv, card_empty]
      omega
  have total : k ≤ ∑ x ∈ S, (T x).card := by
    simpa using (card_le_card cov).trans card_biUnion_le
  calc
    _ ≤ (∑ x ∈ S, ((T x).card : ℝ)) / 2 := by gcongr; exact_mod_cast total
    _ ≤ _ := by
      rw [sum_div]
      apply sum_le_sum
      intro x hx
      have hh : ((T x).card : ℝ) + 2 * (fiber Y x).ncard ≤ 2 * (k : ℝ) := by
        exact_mod_cast bound x hx
      linarith
