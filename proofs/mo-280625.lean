import OMAStatements.S_mo_280625
import Mathlib

-- Problem: mo-280625
-- Upstream: https://mathoverflow.net/questions/280625
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_280625.main := by
  intro G F _ _ n ρ
  refine ⟨Subalgebra.centralizer F (Set.range fun g : G =>
    (ρ g : Matrix (Fin n) (Fin n) F)), ?_⟩
  ext φ
  change (∀ x ∈ Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) F)),
    x * φ = φ * x) ↔ _
  simp
