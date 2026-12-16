import OMAStatements.S_mo_82866
import Mathlib

-- Problem: mo-82866
-- Upstream: https://mathoverflow.net/questions/82866
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_82866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82866.main) := by
  intro h
  let σ : Fin 1 → ℝ := fun _ => 1
  let α : ℕ → Finset (Fin 1) → ℝ := fun p I => if I.card = p then 1 else 0
  have hs : IsSignature σ := fun _ => Or.inl rfl
  have ha (p : ℕ) : IsHomogeneous p (α p) := fun _ hi => if_neg hi
  have e := congrFun (h 1 1 0 1 σ σ (α 0) (α 1) hs hs (ha 0) (ha 1)) {0}
  have c : ({0} : Finset (Fin (1 + 1)))ᶜ = {1} := by decide
  have l (i : Fin 2) : leftPart (m := 1) (n := 1) {i} =
      if i = 0 then {0} else ∅ := by revert i; decide
  have r (i : Fin 2) : rightPart (m := 1) (n := 1) {i} =
      if i = 1 then {0} else ∅ := by revert i; decide
  have u : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
  have v : (∅ : Finset (Fin 1))ᶜ = {0} := by decide
  have s : Fin.append σ σ 1 = 1 := rfl
  have a : invCount ({1} : Finset (Fin (1 + 1))) {0} = 1 := by decide
  simp only [hodgeStar, prodWedge, c, l, r, a] at e
  norm_num [u, v, s, α, σ, invCount] at e
