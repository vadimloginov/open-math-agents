import OMAStatements.S_mo_336047
import Mathlib

-- Problem: mo-336047
-- Upstream: https://mathoverflow.net/questions/336047
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_336047

lemma bound {s : Set ℝ} {a b : ℝ} (hs : s.Nonempty) (hb : 0 ≤ b)
    (h : ∀ x ∈ s, a ≤ x * b) : a ≤ sInf s * b := by
  rcases hb.eq_or_lt with he | hp
  · obtain ⟨x, hx⟩ := hs
    simpa [← he] using h x hx
  · exact (div_le_iff₀ hp).mp (le_csInf hs fun x hx => (div_le_iff₀ hp).mpr (h x hx))

end OMA.Aux_mo_336047

theorem OMA.solution : type_of% @OMA.S_mo_336047.main := by
  constructor
  · intro A B _ _ N N₁ N₂ M M₁ M₂ R E₁ E₂ C D U V hc hd hu hv hn₁ hn₂ hm₁ hm₂
      hmul h₁ h₂ hr he₁ he₂ hprod f g
    calc
      M (f * g) = M (R (E₁ f * E₂ g)) := by rw [hmul, h₁, h₂]
      _ ≤ D * N (E₁ f * E₂ g) := hr _
      _ ≤ D * (C * N₁ (E₁ f) * N₂ (E₂ g)) := mul_le_mul_of_nonneg_left (hprod _ _) hd
      _ ≤ D * (C * (U * M₁ f) * (V * M₂ g)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (he₁ f) hc) (he₂ g) (hn₂ _)
            (mul_nonneg hc (mul_nonneg hu (hm₁ f)))) hd
      _ = _ := by ring
  · intro X Ω A₀ A₁ A₂ N N₁ N₂ C hc hn hn₁ hn₂ hclosed hprod f g hf hg
    obtain ⟨F₀, hF₀, hf₀⟩ := hf
    obtain ⟨G₀, hG₀, hg₀⟩ := hg
    unfold OMA.S_mo_336047.restrictionNorm
    rw [mul_assoc, mul_left_comm]
    refine OMA.Aux_mo_336047.bound ⟨N₁ F₀, F₀, hF₀, hf₀, rfl⟩ ?_ ?_
    · apply mul_nonneg hc
      refine le_csInf ⟨N₂ G₀, G₀, hG₀, hg₀, rfl⟩ ?_
      rintro _ ⟨G, _, _, rfl⟩
      exact hn₂ G
    rintro _ ⟨F, hF, hf', rfl⟩
    rw [← mul_assoc, mul_comm (N₁ F * C)]
    refine OMA.Aux_mo_336047.bound ⟨N₂ G₀, G₀, hG₀, hg₀, rfl⟩ (mul_nonneg (hn₁ F) hc) ?_
    rintro _ ⟨G, hG, hg', rfl⟩
    refine le_trans (csInf_le ?_ ⟨F * G, hclosed F hF G hG, ?_, rfl⟩) ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨H, _, _, rfl⟩
      exact hn H
    · intro x
      simp only [Pi.mul_apply, hf', hg']
    · exact (hprod F hF G hG).trans_eq (by ring)
