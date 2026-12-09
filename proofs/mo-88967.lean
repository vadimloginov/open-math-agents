import OMAStatements.S_mo_88967
import Mathlib

-- Problem: mo-88967
-- Upstream: https://mathoverflow.net/questions/88967
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux88967

lemma alg_countable : {x : ℂ | IsAlgebraic ℤ x}.Countable :=
  Algebraic.countable ℤ ℂ

lemma typeII_countable : {a : ℂ | OMA.S_mo_88967.TypeII a}.Countable := by
  have hA := alg_countable
  have : Countable {x : ℂ | IsAlgebraic ℤ x} := hA.to_subtype
  let f : {x : ℂ | IsAlgebraic ℤ x} × {x : ℂ | IsAlgebraic ℤ x} × ℤ → ℂ :=
    fun t => Complex.exp ((Complex.log t.2.1 + 2 * Real.pi * Complex.I * t.2.2) / t.1)
  refine (Set.countable_range f).mono ?_
  rintro a ⟨ha, b, hb0, hb, hc⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha isAlgebraic_zero
  rw [Complex.cpow_def_of_ne_zero ha0] at hc
  have hc0 : Complex.exp (Complex.log a * b) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((Complex.exp_log hc0).symm)
  refine ⟨(⟨b, hb⟩, ⟨_, hc⟩, k), ?_⟩
  simp only [f]
  have : (Complex.log (Complex.exp (Complex.log a * b)) + 2 * Real.pi * Complex.I * ((k : ℤ) : ℂ)) / b
      = Complex.log a := by
    rw [div_eq_iff hb0]
    linear_combination -hk
  rw [this, Complex.exp_log ha0]

end OMA.Aux88967

open OMA.Aux88967 in
theorem OMA.solution : type_of% @OMA.S_mo_88967.main := by
  have hII := typeII_countable
  have hnot : {a : ℂ | ¬ OMA.S_mo_88967.TypeI a}.Countable := by
    refine (alg_countable.union hII).mono ?_
    intro a ha
    simp only [Set.mem_ofPred_eq, OMA.S_mo_88967.TypeI, not_and_or, not_forall] at ha
    by_cases h : IsAlgebraic ℤ a
    · exact Or.inl h
    · right
      rcases ha with h1 | ⟨b, hb0, hb, hc⟩
      · exact absurd (fun h2 => h1 h2) (fun h3 => h3 h)
      · exact ⟨h, b, hb0, hb, by simpa [Transcendental] using hc⟩
  refine ⟨hII, ?_, hnot.measure_zero _⟩
  intro hI
  have : (Set.univ : Set ℂ).Countable := by
    have : (Set.univ : Set ℂ) = {a | OMA.S_mo_88967.TypeI a} ∪ {a | ¬ OMA.S_mo_88967.TypeI a} := by
      ext a; by_cases h : OMA.S_mo_88967.TypeI a <;> simp [h]
    rw [this]; exact hI.union hnot
  exact not_countable_complex this
