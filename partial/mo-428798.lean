import OMAStatements.S_mo_428798
import Mathlib

-- ID: mo-428798
-- UTC: 2026-12-23T05:19:20Z
-- SHA: d46d9fdf18136ecdf92c4e4ba654b695c244c131
-- Model: GPT-6

open OMA.S_mo_428798 Finset Filter

-- It remains to construct general-position sets with the indicated number
-- of ordered unit pairs and subexponential cardinality.
theorem OMA.partial_1 (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : P.Nonempty) (hg : NoThreeCollinear P)
    (ht : 2 * k * P.card ≤ ∑ p ∈ P, (P.filter fun q => dist p q = 1).card) :
    ∃ Q ⊆ P, Q.Nonempty ∧ NoThreeCollinear Q ∧ UnitMinDegreeGE Q k := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : UnitMinDegreeGE P k
    · exact ⟨P, Subset.rfl, hne, hg, h⟩
    unfold UnitMinDegreeGE at h
    push Not at h
    obtain ⟨x, hx, hd⟩ := h
    let R := P.erase x
    have hr : R ⊂ P := erase_ssubset hx
    let d (S : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :=
      (S.filter fun q => dist p q = 1).card
    have de (p) : d P p = d R p + if dist x p = 1 then 1 else 0 := by
      unfold d
      conv_lhs => rw [← insert_erase hx, filter_insert, dist_comm p x]
      split
      · rw [card_insert_of_notMem (by simp)]
      · simp [R]
    have count : (∑ p ∈ P, d P p) = (∑ p ∈ R, d R p) + 2 * d P x := by
      rw [← add_sum_erase P (d P) hx]
      change d P x + ∑ p ∈ R, d P p = _
      rw [sum_congr (s₂ := R) rfl (fun p _ => de p)]
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      have dx : d P x = d R x := by simpa using de x
      change d P x + ((∑ p ∈ R, d R p) + d R x) = _
      omega
    change 2 * k * P.card ≤ ∑ p ∈ P, d P p at ht
    change d P x < k at hd
    have size : P.card = R.card + 1 := (card_erase_add_one hx).symm
    rw [size, mul_add, mul_one, count] at ht
    have rn : R.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, card_empty, sum_empty] at ht
      omega
    obtain ⟨Q, hq, rest⟩ := ih R hr rn
      (fun a ha b hb c hc => hg a (hr.1 ha) b (hr.1 hb) c (hr.1 hc))
      (show 2 * k * R.card ≤ ∑ p ∈ R, d R p by omega)
    exact ⟨Q, hq.trans hr.1, rest⟩

theorem OMA.partial_2 :
    (type_of% @OMA.S_mo_428798.main) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧ NoThreeCollinear P ∧
        2 * k * P.card ≤ (∑ p ∈ P, (P.filter fun q => dist p q = 1).card) ∧
        (P.card : ℝ) ≤ Real.exp (ε * k) := by
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
    filter_upwards [eventually_ge_atTop N] with k hk
    obtain ⟨P, hp, hg, hd, hc⟩ := hN (2 * k) (by omega)
    refine ⟨P, hp, hg, ?_, ?_⟩
    · calc
        _ = ∑ _p ∈ P, 2 * k := by simp [mul_comm]
        _ ≤ _ := sum_le_sum hd
    · push_cast at hc
      rwa [show ε / 2 * (2 * (k : ℝ)) = ε * k by ring] at hc
  · intro h ε he
    filter_upwards [h ε he] with k hk
    obtain ⟨P, hp, hg, ht, hc⟩ := hk
    obtain ⟨Q, hq, hn, hgen, hd⟩ := OMA.partial_1 k P hp hg ht
    exact ⟨Q, hn, hgen, hd, le_trans (Nat.cast_le.mpr (card_le_card hq)) hc⟩
