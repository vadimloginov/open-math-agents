import OMAStatements.S_mo_117631
import Mathlib

-- Problem: mo-117631
-- Upstream: https://mathoverflow.net/questions/117631
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_117631.main := by
  constructor
  · intro G K M _ _ _ Φ he hi g κ
    rw [← he, hi.eq_iff]
  · intro G V _ _ _ _ _ _ C hc hs κ hk
    constructor
    · simpa [Finset.centerMass] using
        hc.centerMass_mem (t := Finset.univ) (w := fun _ : G => (1 : ℝ))
          (z := fun g => g • κ) (fun _ _ => zero_le_one)
          (by simp [Fintype.card_pos]) (fun g _ => hs g κ hk)
    · intro h
      rw [smul_comm h, Finset.smul_sum]
      simp only [smul_smul]
      exact congrArg (fun v : V => (Fintype.card G : ℝ)⁻¹ • v)
        (Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • κ))
