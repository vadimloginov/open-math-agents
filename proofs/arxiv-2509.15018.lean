import OMAStatements.S_arxiv_2509_15018
import Mathlib

-- Problem: arxiv-2509.15018
-- Upstream: https://arxiv.org/abs/2509.15018
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_arxiv_2509_15018

open OMA.S_arxiv_2509_15018 Polynomial

lemma odd_h : homogeneous true h := by
  simp [homogeneous, signed, sigma, h]

lemma square_ne : h * h ≠ -(h * h) := by
  intro e
  have he := congrArg (fun a : A => eval (1 : ℤ) (eval (0 : Polynomial ℤ) a)) e
  simp [h] at he

end OMA.Aux_arxiv_2509_15018

open OMA.Aux_arxiv_2509_15018 OMA.S_arxiv_2509_15018

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_15018.main) := by
  rintro ⟨_, _, _, _, _, comm⟩
  exact square_ne (comm true true h h odd_h odd_h)
