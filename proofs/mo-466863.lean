import OMAStatements.S_mo_466863
import Mathlib

-- Problem: mo-466863
-- Upstream: https://mathoverflow.net/questions/466863
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_466863

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466863.main) := by
  intro h
  let A : Fin 1 → Mat 1 := fun _ => 1
  have hn : ∀ j, Nonresonant (A j) := by
    intro j a ha b hb k hk
    simp only [A, spectrum.one_eq, Set.mem_singleton_iff] at ha hb
    simpa [ha, hb, eq_comm] using hk
  have he : localExponential (1 : Mat 1) = 1 := by
    unfold localExponential
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext i
    simp [← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]
  obtain ⟨e⟩ := h 1 1 Nat.one_pos Nat.one_pos A hn
  have hm : MultiplicativeTuples A := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro j
      exact ⟨1, by simp [A, conjugate, he]⟩
    · simp [List.ofFn_succ]
  have empty : ∀ x : AdditiveSpace A, False := by
    refine Quot.ind ?_
    rintro ⟨B, horb, hsum⟩
    obtain ⟨g, hg⟩ := horb 0
    simp only [A, conjugate, mul_one, Units.mul_inv] at hg
    rw [Fin.sum_univ_one, ← hg] at hsum
    exact one_ne_zero hsum
  exact empty (e.symm (Quot.mk _ hm))
