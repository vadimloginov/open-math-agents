import OMAStatements.S_mo_392364
import Mathlib

-- Problem: mo-392364
-- Upstream: https://mathoverflow.net/questions/392364
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_392364.main := by
  intro ι _ K w hK hw
  classical
  set d : ι → ℝ := fun i => if w i = 0 then 1 else w i with hd
  set δ : ℝ := (insert 1 (Finset.univ.image d)).min' (by simp) with hδ
  have hδpos : 0 < δ := by
    have := Finset.min'_mem (insert 1 (Finset.univ.image d)) (by simp)
    rw [← hδ] at this
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at this
    rcases this with h | ⟨i, hi⟩
    · rw [h]; norm_num
    · rw [← hi, hd]; dsimp only; split_ifs with h0
      · norm_num
      · exact lt_of_le_of_ne (hw i) (Ne.symm h0)
  have hδle : ∀ i, w i ≠ 0 → δ ≤ w i := by
    intro i hi
    have : δ ≤ d i := Finset.min'_le _ _ (by simp)
    simpa [hd, hi] using this
  refine ⟨δ, hδpos, fun e he heδ => ?_⟩
  let m : (ι → ℝ) → ℝ := fun x => ∑ i, if w i = 0 then x i else 0
  have hmc : Continuous m := by
    apply continuous_finsetSum
    intro i _
    by_cases hi : w i = 0
    · simp only [hi, if_true]; exact continuous_apply i
    · simp only [hi, if_false]; exact continuous_const
  have hm : ∀ x, OMA.S_mo_392364.low K w e x → 0 < m x := by
    intro x ⟨⟨hx0, hx1, _⟩, hh⟩
    by_contra hneg
    have hm0 : m x = 0 := le_antisymm (not_lt.1 hneg)
      (Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hx0 i])
    have hz : ∀ i, w i = 0 → x i = 0 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        show 0 ≤ (if w j = 0 then x j else 0); split_ifs <;> simp [hx0 j])).1 hm0 i (Finset.mem_univ _)
      simpa [hi] using this
    have : δ ≤ OMA.S_mo_392364.height w x := by
      unfold OMA.S_mo_392364.height
      calc δ = ∑ i, δ * x i := by rw [← Finset.mul_sum, hx1, mul_one]
        _ ≤ ∑ i, w i * x i := Finset.sum_le_sum fun i _ => by
          by_cases hi : w i = 0
          · simp [hz i hi, hi]
          · exact mul_le_mul_of_nonneg_right (hδle i hi) (hx0 i)
    linarith
  refine ⟨fun p i => (1 - p.1) * p.2 i + p.1 * (if w i = 0 then p.2 i / m p.2 else 0), ?_, ?_, ?_, ?_⟩
  · apply continuousOn_pi.2
    intro i
    by_cases hi : w i = 0
    · simp only [hi, if_true]
      apply ContinuousOn.add (by fun_prop)
      apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.div (by fun_prop) (hmc.comp continuous_snd).continuousOn
      intro p hp; exact (hm p.2 hp).ne'
    · simp only [hi, if_false]; fun_prop
  · intro x hx
    have hmx := hm x hx
    refine ⟨by funext i; simp, ?_⟩
    unfold OMA.S_mo_392364.height
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : w i = 0 <;> simp [hi]
  · intro x hx t ⟨ht0, ht1⟩
    have hmx := hm x hx
    obtain ⟨⟨hx0, hx1, hxK⟩, hh⟩ := hx
    have hr0 : ∀ i, 0 ≤ (if w i = 0 then x i / m x else 0) := fun i => by
      split_ifs
      · exact div_nonneg (hx0 i) hmx.le
      · rfl
    have hrs : ∑ i, (if w i = 0 then x i / m x else 0) = 1 := by
      have : ∀ i, (if w i = 0 then x i / m x else 0) = (if w i = 0 then x i else 0) / m x := by
        intro i; split_ifs <;> simp
      simp only [this, ← Finset.sum_div]
      exact div_self hmx.ne'
    have hrh : ∑ i, w i * (if w i = 0 then x i / m x else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by by_cases hi : w i = 0 <;> simp [hi]
    have hh0 : 0 ≤ OMA.S_mo_392364.height w x :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx0 i)
    refine ⟨⟨fun i => ?_, ?_, ?_⟩, ?_⟩
    · have := hr0 i
      dsimp only
      have := hx0 i
      nlinarith
    · dsimp only
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx1, hrs]; ring
    · apply hK _ hxK
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi ⊢
      by_contra hxi
      have : x i = 0 := le_antisymm (not_lt.1 hxi) (hx0 i)
      simp [this] at hi
    · unfold OMA.S_mo_392364.height at hh hh0 ⊢
      have : ∑ i, w i * ((1 - t) * x i + t * (if w i = 0 then x i / m x else 0))
          = (1 - t) * ∑ i, w i * x i + t * ∑ i, w i * (if w i = 0 then x i / m x else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hrh]
      nlinarith
  · intro x ⟨hx0, hx1, _⟩ hh t
    have hz : ∀ i, w i ≠ 0 → x i = 0 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (hx0 j))).1 hh i
        (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hi
      · exact h
    have hm1 : m x = 1 := by
      rw [← hx1]; exact Finset.sum_congr rfl fun i _ => by
        by_cases hi : w i = 0
        · simp [hi]
        · simp [hi, hz i hi]
    funext i
    by_cases hi : w i = 0
    · simp only [hi, if_true, hm1, div_one]; ring
    · simp only [hi, if_false, hz i hi]; ring
