import OMAStatements.S_mo_331926
import Mathlib
-- ID: mo-331926
-- UTC: 2026-12-22T18:48:23Z
-- SHA: 2e6f74787fe502d5d18dff7d8f67161c0180a8d4
-- Model: GPT-6

open MeasureTheory OMA.S_mo_331926

theorem OMA.solution : type_of% @OMA.S_mo_331926.main := by
  intro n hn
  rintro ⟨V, hV⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hz : GlobalBV (fun _ : Space n => (0 : ℝ)) := by
    refine ⟨integrable_zero _ _ _, 0, ?_⟩
    intros
    simp
  have hm := (hV _ measurable_const).mp hz
  have he : modulus (fun _ : Space n => (0 : ℝ)) = modulus (fun _ : Space n => (1 : ℝ)) := by
    funext x ε
    simp only [modulus, sub_self]
  rw [he] at hm
  have hi := ((hV _ measurable_const).mpr hm).1
  have hf := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi
  have ht := hf.measure_univ_lt_top
  rw [measure_univ_of_isAddLeftInvariant] at ht
  exact lt_irrefl _ ht
