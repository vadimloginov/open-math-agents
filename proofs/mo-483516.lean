import OMAStatements.S_mo_483516
import Mathlib

-- Problem: mo-483516
-- Upstream: https://mathoverflow.net/questions/483516
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial OMA.S_mo_483516 in
theorem OMA.solution : type_of% @OMA.S_mo_483516.main := by
  have mixed (f : MvPolynomial (Fin 2) ℂ) :
      pderiv (0 : Fin 2) (pderiv (1 : Fin 2) f) =
      pderiv (1 : Fin 2) (pderiv (0 : Fin 2) f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      fin_cases i <;> simp [map_add, pderiv_X, hf, add_comm]
  have div (f : MvPolynomial (Fin 2) ℂ) : holoDiv (hamField f) = 0 := by
    simp [holoDiv, hamField, mixed]
  refine ⟨?_, ?_, ?_, ?_, div, ?_⟩
  · intro f g
    unfold poissonBracket
    ring
  · intro f g h
    simp only [poissonBracket, pderiv_mul]
    ring
  · intro f g h
    simp only [poissonBracket, map_sub, pderiv_mul, mixed]
    ring
  · intro f g
    apply Prod.ext <;>
      simp only [lieBracket, hamField, poissonBracket, map_neg, map_sub, pderiv_mul, mixed] <;>
      ring
  · refine ⟨(X 0, 0), ?_, ?_⟩
    · simp [holoDiv]
    · intro f hf
      have h := div f
      rw [hf] at h
      simp [holoDiv] at h
