import OMAStatements.S_mo_260421
import Mathlib

-- Problem: mo-260421
-- Upstream: https://mathoverflow.net/questions/260421
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_260421.main := by
  intro V _ _ H hmul hadd hsym
  have skew (u v : V) : (H v u).im = -(H u v).im := by
    rw [hsym u v]
    rfl
  dsimp only
  refine ⟨?_, skew, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    linarith [skew u u]
  · intro r u v
    rw [hmul]
    simp
  · intro u₁ u₂ v
    rw [hadd, Complex.add_im]
  · intro r u v
    rw [skew _ u, hmul, Complex.mul_im, skew u v]
    simp
  · intro u v₁ v₂
    rw [skew _ u, hadd, Complex.add_im, skew u v₁, skew u v₂]
    ring
  · intro u v
    rw [hmul]
    apply Complex.ext <;> simp
