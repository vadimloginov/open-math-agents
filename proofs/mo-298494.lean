import OMAStatements.S_mo_298494
import Mathlib

-- Problem: mo-298494
-- Upstream: https://mathoverflow.net/questions/298494
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_298494.main := by
  rintro i j hij ⟨f, hf⟩
  have hc : Function.Injective (fun k : Fin 5 => ((k : ℕ) : ℂ)) := by
    intro a b h
    exact Fin.ext (Nat.cast_injective h)
  have hd : Function.Injective (fun k : Fin 5 => 2 * ((k : ℕ) : ℂ)) := by
    intro a b h
    exact hc (mul_left_cancel₀ two_ne_zero h)
  have h1 := hf ⟨_, hc⟩
  have h2 := hf ⟨_, hd⟩
  have e : OMA.S_mo_298494.orbit ⟨_, hc⟩ = OMA.S_mo_298494.orbit ⟨_, hd⟩ :=
    Quot.sound ⟨2, 0, two_ne_zero, fun k => by simp⟩
  rw [← e, h1] at h2
  apply hij
  apply hc
  dsimp only at h2 ⊢
  linear_combination -h2
