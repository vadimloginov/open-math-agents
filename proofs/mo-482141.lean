import OMAStatements.S_mo_482141
import Mathlib

-- Problem: mo-482141
-- Upstream: https://mathoverflow.net/questions/482141
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_482141.main := by
  intro α hα
  have P3 : ∀ c k t : ℂ, t ^ 2 * (k ^ 2 - 1) = k ^ 2 →
      OMA.S_mo_482141.octic c k = (k ^ 2 - 1) ^ 4 *
        (OMA.S_mo_482141.hermiteQuartic (α * c) t * OMA.S_mo_482141.hermiteQuartic (α * c) (-t)) := by
    intro c k t h
    have hk : k ^ 2 - 1 ≠ 0 := by
      intro h0
      have : k ^ 2 = 1 := by linear_combination h0
      rw [h0, this] at h; norm_num at h
    have ht : t ^ 2 = k ^ 2 / (k ^ 2 - 1) := by field_simp; linear_combination h
    have e : OMA.S_mo_482141.hermiteQuartic (α * c) t * OMA.S_mo_482141.hermiteQuartic (α * c) (-t)
        = 16 * (t ^ 2 + 1) ^ 4 + c ^ 4 * t ^ 2 * (t ^ 2 - 1) ^ 2 := by
      unfold OMA.S_mo_482141.hermiteQuartic
      linear_combination (-c ^ 4 * t ^ 2 * (t ^ 2 - 1) ^ 2) * hα
    rw [e, ht]
    unfold OMA.S_mo_482141.octic
    field_simp
    ring
  refine ⟨?_, ?_, P3, ?_⟩
  · intro a b d k hd hk h1 h2
    have hb : b ^ 8 = 1 / d ^ 8 - 1 := by linear_combination -h2
    rw [hb]
    have : k ^ 2 - 1 = -d ^ 8 := by linear_combination hk + h1
    rw [this]; field_simp; linear_combination -hk - h1
  · intro c y
    linear_combination (-5 * α * y - α * c) * hα
  · intro c k
    by_cases hk : k ^ 2 - 1 = 0
    · have hk2 : k ^ 2 = 1 := by linear_combination hk
      constructor
      · intro h
        unfold OMA.S_mo_482141.octic at h
        have e : (256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16 : ℂ)
            = 256 * (k^2)^4 - 512 * (k^2)^3 + (384 + c ^ 4) * (k^2)^2 - (128 + c ^ 4) * k ^ 2 + 16 := by ring
        rw [e, hk2] at h
        exfalso
        have h16 : (16 : ℂ) = 0 := by linear_combination h
        norm_num at h16
      · rintro ⟨t, ht, -⟩; rw [hk, hk2] at ht; simp at ht
    · obtain ⟨t, htt⟩ := IsAlgClosed.exists_eq_mul_self (k ^ 2 / (k ^ 2 - 1))
      have ht : t ^ 2 * (k ^ 2 - 1) = k ^ 2 := by rw [sq, ← htt]; field_simp
      have ht' : (-t) ^ 2 * (k ^ 2 - 1) = k ^ 2 := by rw [neg_sq]; exact ht
      rw [P3 c k t ht]
      constructor
      · intro h
        rcases mul_eq_zero.1 h with h | h
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hk
        rcases mul_eq_zero.1 h with h | h
        · exact ⟨t, ht, h⟩
        · exact ⟨-t, ht', h⟩
      · rintro ⟨s, hs, hq⟩
        have h3 : (s - t) * (s + t) = 0 := by
          have := mul_right_cancel₀ hk (hs.trans ht.symm); linear_combination this
        rcases mul_eq_zero.1 h3 with h | h
        · have : s = t := by linear_combination h
          subst this; simp [hq]
        · have : s = -t := by linear_combination h
          subst this; simp [hq]
