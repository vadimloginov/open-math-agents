import OMAStatements.S_mo_237260
import Mathlib

-- Problem: mo-237260
-- Upstream: https://mathoverflow.net/questions/237260
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_237260.main := by
  intro E F G _ _ _ _ _ _ S D P B c ε Δ L _ hsmall hker hsplit hbound hpert
  have lower : ∀ x ∈ B, (c - ε) * ‖x‖ ≤ ‖L x‖ := by
    intro x hx
    have ht := norm_add_le (L x) (-(P (S x)))
    rw [norm_neg, ← sub_eq_add_neg] at ht
    have he : L x - P (S x) = Δ x := add_sub_cancel_right _ _
    rw [he] at ht
    rw [sub_mul]
    linarith [hbound x hx, hpert x hx]
  have inj : ∀ x ∈ B, L x = 0 → x = 0 := by
    intro x hx hz
    by_contra hn
    have h := lower x hx
    rw [hz, norm_zero] at h
    exact (mul_pos (sub_pos.mpr hsmall) (norm_pos_iff.mpr hn)).not_ge h
  have incl : LinearMap.ker Δ ≤ LinearMap.ker L := by
    rw [hker]
    intro x hx
    change (D + P) (S x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  refine ⟨le_antisymm ?_ incl, lower, inj⟩
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hsplit x
  have hz := LinearMap.mem_ker.mp hx
  rw [map_add, LinearMap.mem_ker.mp (incl ha), zero_add] at hz
  rwa [inj b hb hz, add_zero]
