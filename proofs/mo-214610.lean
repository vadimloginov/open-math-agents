import OMAStatements.S_mo_214610
import Mathlib

-- Problem: mo-214610
-- Upstream: https://mathoverflow.net/questions/214610
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux214610

open MeasureTheory OMA.S_mo_214610

lemma fract_shift (t c : ℝ) : Int.fract (t + c) = Int.fract (t + Int.fract c) := by
  conv_lhs => rw [← Int.floor_add_fract c]
  rw [show t + ((⌊c⌋ : ℝ) + Int.fract c) = (t + Int.fract c) + (⌊c⌋ : ℤ) by ring,
    Int.fract_add_intCast]

lemma fract_eq_of (a b : ℝ) (z : ℤ) (h0 : 0 ≤ b) (h1 : b < 1) (h : a - b = z) :
    Int.fract a = b := (Int.fract_eq_iff).2 ⟨h0, h1, z, h⟩

lemma exists_lt (c : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x + 1/4 ≤ 1 ∧
    ∀ t ∈ Set.Ico x (x + 1/4), Int.fract (t + c) < 1/2 := by
  have h0 := Int.fract_nonneg c
  have h1 := Int.fract_lt_one c
  by_cases hc : Int.fract c < 1/4
  · refine ⟨0, le_refl _, by norm_num, fun t ht => ?_⟩
    obtain ⟨ht0, ht1⟩ := ht
    rw [fract_shift, fract_eq_of _ (t + Int.fract c) 0 (by linarith) (by linarith) (by simp)]
    linarith
  · push Not at hc
    refine ⟨1 - Int.fract c, by linarith, by linarith, fun t ht => ?_⟩
    obtain ⟨ht0, ht1⟩ := ht
    rw [fract_shift, fract_eq_of _ (t + Int.fract c - 1) 1
        (by linarith) (by linarith) (by simp)]
    linarith

lemma exists_ge (c : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x + 1/4 ≤ 1 ∧
    ∀ t ∈ Set.Ico x (x + 1/4), ¬ Int.fract (t + c) < 1/2 := by
  have h0 := Int.fract_nonneg c
  have h1 := Int.fract_lt_one c
  by_cases hc : Int.fract c ≤ 1/2
  · refine ⟨1/2 - Int.fract c, by linarith, by linarith, fun t ht => ?_⟩
    obtain ⟨ht0, ht1⟩ := ht
    rw [fract_shift, fract_eq_of _ (t + Int.fract c) 0
        (by linarith) (by linarith) (by simp)]
    linarith
  · push Not at hc
    by_cases hc' : Int.fract c ≤ 3/4
    · refine ⟨0, le_refl _, by norm_num, fun t ht => ?_⟩
      obtain ⟨ht0, ht1⟩ := ht
      rw [fract_shift, fract_eq_of _ (t + Int.fract c) 0
        (by linarith) (by linarith) (by simp)]
      linarith
    · push Not at hc'
      refine ⟨3/2 - Int.fract c, by linarith, by linarith, fun t ht => ?_⟩
      obtain ⟨ht0, ht1⟩ := ht
      rw [fract_shift, fract_eq_of _ (t + Int.fract c - 1) 1
        (by linarith) (by linarith) (by simp)]
      linarith

lemma pos_of_sections {k : ℕ} (μ : Measure (ℕ → Fin k)) [IsProbabilityMeasure μ]
    (S : Set ((ℕ → Fin k) × ℝ)) (hS : MeasurableSet S)
    (h : ∀ a, ∃ x : ℝ, Set.Ico x (x + 1/4) ⊆ Prod.mk a ⁻¹' S) :
    (μ.prod volume) S ≠ 0 := by
  rw [Measure.prod_apply hS]
  have : ∫⁻ _a, (1/4 : ENNReal) ∂μ ≤ ∫⁻ a, volume (Prod.mk a ⁻¹' S) ∂μ := by
    apply lintegral_mono
    intro a
    obtain ⟨x, hx⟩ := h a
    calc (1/4 : ENNReal) = volume (Set.Ico x (x + 1/4)) := by
          rw [Real.volume_Ico, show x + 1/4 - x = (4:ℝ)⁻¹ by ring,
            ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      _ ≤ _ := measure_mono hx
  rw [lintegral_const, measure_univ, mul_one] at this
  intro h0
  rw [h0] at this
  norm_num at this

theorem part1 (k : ℕ) (μ : Measure (ℕ → Fin k)) (hμ : IsProbabilityMeasure μ)
    (f : (ℕ → Fin k) → ℝ) (hfm : Measurable f) (hf1 : ∀ a, 1 ≤ f a)
    (g : (ℕ → Fin k) → ℤ) (u : (ℕ → Fin k) → ℝ) (hu : Measurable u)
    (hfg : ∀ a, f a = g a + u (shiftMap a) - u a) :
    ¬ PreErgodic (timeOne f) (suspMeasure μ f) := by
  intro hE
  set s : Set ((ℕ → Fin k) × ℝ) := {p | Int.fract (p.2 + u p.1) < 1/2} with hs_def
  have hφ : Measurable fun p : (ℕ → Fin k) × ℝ => Int.fract (p.2 + u p.1) :=
    measurable_fract.comp (measurable_snd.add (hu.comp measurable_fst))
  have hs : MeasurableSet s := measurableSet_lt hφ measurable_const
  have hsusp : MeasurableSet (suspSet f) :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hfm.comp measurable_fst))
  have hinv : timeOne f ⁻¹' s = s := by
    ext ⟨a, t⟩
    simp only [Set.mem_preimage, hs_def, Set.mem_ofPred_eq, timeOne]
    split_ifs
    · simp only
      rw [show t + 1 + u a = (t + u a) + 1 by ring, Int.fract_add_one]
    · simp only
      rw [show t + 1 - f a + u (shiftMap a) = (t + u a) + ((1 - g a : ℤ) : ℝ) by
        rw [hfg a]; push_cast; ring, Int.fract_add_intCast]
  rcases hE.measure_self_or_compl_eq_zero hs hinv with h | h
  · unfold suspMeasure at h
    rw [Measure.restrict_apply hs] at h
    refine pos_of_sections μ _ (hs.inter hsusp) (fun a => ?_) h
    obtain ⟨x, hx0, hx1, hx⟩ := exists_lt (u a)
    refine ⟨x, fun t ht => ?_⟩
    have := hf1 a
    exact ⟨hx t ht, by linarith [ht.1], by linarith [ht.2]⟩
  · unfold suspMeasure at h
    rw [Measure.restrict_apply hs.compl] at h
    refine pos_of_sections μ _ (hs.compl.inter hsusp) (fun a => ?_) h
    obtain ⟨x, hx0, hx1, hx⟩ := exists_ge (u a)
    refine ⟨x, fun t ht => ?_⟩
    have := hf1 a
    exact ⟨hx t ht, by linarith [ht.1], by linarith [ht.2]⟩

end OMA.Aux214610

open MeasureTheory OMA.S_mo_214610 in
theorem OMA.solution : type_of% @OMA.S_mo_214610.main := by
  refine ⟨OMA.Aux214610.part1, fun μ hμ => ⟨?_, ?_⟩⟩
  · rintro ⟨c, u, h⟩
    have h0 := h (fun _ => 0)
    have h1 := h (fun _ => 1)
    have e0 : shiftMap (fun _ : ℕ => (0 : Fin 2)) = fun _ => 0 := rfl
    have e1 : shiftMap (fun _ : ℕ => (1 : Fin 2)) = fun _ => 1 := rfl
    rw [e0] at h0
    rw [e1] at h1
    simp at h0 h1
    linarith
  · refine OMA.Aux214610.part1 2 μ hμ _ ?_ ?_ (fun a => 1 + ((a 0 : ℕ) : ℤ)) (fun _ => 0)
      measurable_const ?_
    · exact (measurable_of_countable (fun i : Fin 2 => 1 + ((i : ℕ) : ℝ))).comp
        (measurable_pi_apply 0)
    · intro a; simp
    · intro a; push_cast; ring
