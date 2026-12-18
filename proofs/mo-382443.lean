import OMAStatements.S_mo_382443
import Mathlib

-- Problem: mo-382443
-- Upstream: https://mathoverflow.net/questions/382443
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol382443
open MeasureTheory OMA.S_mo_382443
open scoped ENNReal

lemma nullHyp (k : ℕ) (i : Fin k) :
    volume {x : Coordinates k | x (Sum.inl i) = 0} = 0 := by
  have hsub : {x : Coordinates k | x (Sum.inl i) = 0} ⊆
      Set.univ.pi (Function.update (fun _ => Set.univ) (Sum.inl i) {0}) := by
    intro x hx j _
    by_cases h : j = Sum.inl i
    · subst h; simpa using hx
    · simp [Function.update_of_ne h]
  refine le_antisymm ?_ zero_le
  refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi]
  refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) ?_)
  simp

lemma key (k : ℕ) (center : coordinateDomain k) (r : ℝ) (hr : 0 < r) :
    volume (ball k center r) = ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (center.val (Sum.inl i))) := by
  obtain ⟨c, hc⟩ := center
  let box : (Fin k ⊕ Fin k) → Set ℝ := Sum.elim
    (fun i => Set.Icc (max 0 (c (Sum.inl i) - r)) (c (Sum.inl i) + r))
    (fun i => Set.Icc (c (Sum.inr i) - r) (c (Sum.inr i) + r))
  have hball : ∀ x, x ∈ ball k ⟨c, hc⟩ r ↔ x ∈ coordinateDomain k ∧ ∀ j, |x j - c j| ≤ r := by
    intro x
    simp only [ball, Set.mem_setOf_eq]
    rw [pi_norm_le_iff_of_nonneg hr.le]
    simp [Real.norm_eq_abs]
  have hsub : ball k ⟨c, hc⟩ r ⊆ Set.univ.pi box := by
    intro x hx j _
    rw [hball] at hx
    obtain ⟨hd, hx⟩ := hx
    have := abs_le.1 (hx j)
    rcases j with i | i
    · have := (hd i).1
      simp only [box, Sum.elim_inl, Set.mem_Icc, max_le_iff]
      refine ⟨⟨this, by linarith⟩, by linarith⟩
    · simp only [box, Sum.elim_inr, Set.mem_Icc]; constructor <;> linarith
  have hdiff : Set.univ.pi box \ ball k ⟨c, hc⟩ r ⊆
      ⋃ i : Fin k, {x : Coordinates k | x (Sum.inl i) = 0} := by
    intro x ⟨hx, hnb⟩
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at hne
    apply hnb
    rw [hball]
    have hb : ∀ j, x j ∈ box j := fun j => hx j (Set.mem_univ _)
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := hb (Sum.inl i)
      simp only [box, Sum.elim_inl, Set.mem_Icc, max_le_iff] at this
      exact ⟨this.1.1, fun h => absurd h (hne i)⟩
    · have := hb j
      rcases j with i | i
      · simp only [box, Sum.elim_inl, Set.mem_Icc, max_le_iff] at this
        rw [abs_le]; constructor <;> linarith
      · simp only [box, Sum.elim_inr, Set.mem_Icc] at this
        rw [abs_le]; constructor <;> linarith
  have hnull : volume (Set.univ.pi box \ ball k ⟨c, hc⟩ r) = 0 :=
    measure_mono_null hdiff (measure_iUnion_null fun i => nullHyp k i)
  have heq : volume (ball k ⟨c, hc⟩ r) = volume (Set.univ.pi box) := by
    refine le_antisymm (measure_mono hsub) ?_
    calc volume (Set.univ.pi box)
        ≤ volume (ball k ⟨c, hc⟩ r) + volume (Set.univ.pi box \ ball k ⟨c, hc⟩ r) :=
          (measure_mono (fun x hx => by
            by_cases h : x ∈ ball k ⟨c, hc⟩ r
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)).trans (measure_union_le _ _)
      _ = _ := by rw [hnull, add_zero]
  rw [heq, volume_pi_pi, Fintype.prod_sum_type, mul_comm]
  congr 1
  · simp only [box, Sum.elim_inr, Real.volume_Icc]
    rw [show ENNReal.ofReal (2 * r) ^ k = ∏ _i : Fin k, ENNReal.ofReal (2 * r) by simp]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; ring
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [box, Sum.elim_inl, Real.volume_Icc]
    congr 1
    have := (hc i).1
    rcases le_total r (c (Sum.inl i)) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring

end OMA.Sol382443

theorem OMA.solution : type_of% @OMA.S_mo_382443.main := by
  intro k scale center r _ _ hr
  have hmeas : ∀ (c : OMA.S_mo_382443.coordinateDomain k) (s : ℝ),
      OMA.S_mo_382443.thurstonMeasure k scale (OMA.S_mo_382443.ball k c s) =
        scale * MeasureTheory.volume (OMA.S_mo_382443.ball k c s) := by
    intro c s
    simp only [OMA.S_mo_382443.thurstonMeasure, MeasureTheory.Measure.smul_apply, smul_eq_mul]
    rw [MeasureTheory.Measure.restrict_eq_self]
    exact fun x hx => hx.1
  have h1 := OMA.Sol382443.key k center r hr
  have h0 := OMA.Sol382443.key k (OMA.S_mo_382443.zeroCenter k) 1 one_pos
  refine ⟨by rw [hmeas, h1, mul_assoc], ?_⟩
  rw [hmeas, hmeas, h1, h0]
  have hz : ∏ i : Fin k, ENNReal.ofReal
      (1 + min 1 ((OMA.S_mo_382443.zeroCenter k).val (Sum.inl i))) = 1 := by
    simp [OMA.S_mo_382443.zeroCenter]
  rw [hz, mul_one, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_pow hr.le, mul_assoc scale (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_assoc]
  congr 3; ring
