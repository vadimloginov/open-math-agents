import OMAStatements.S_mo_263082
import Mathlib

-- Problem: mo-263082
-- Upstream: https://mathoverflow.net/questions/263082
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_263082.main := by
  constructor
  · intro M E supp A Ω Ω' c hΩ hc hex hl
    obtain ⟨x, y, hx, hy⟩ := hex
    let S := fun B : Set ℂ =>
      {e : ℝ | ∃ u v : M, supp u ⊆ A ∧ supp v ⊆ B ∧ e = E u v}
    have hsub : S Ω'ᶜ ⊆ S Ωᶜ := by
      rintro e ⟨u, v, hu, hv, rfl⟩
      exact ⟨u, v, hu, hv.trans (Set.compl_subset_compl.mpr hΩ), rfl⟩
    have hn : (S Ω'ᶜ).Nonempty := ⟨E x y, x, y, hx, hy, rfl⟩
    have hb : c ∈ lowerBounds (S Ωᶜ) := by
      rintro e ⟨u, v, hu, hv, rfl⟩
      exact hl u v hu hv
    have he : sInf (S Ωᶜ) ≤ sInf (S Ω'ᶜ) :=
      csInf_le_csInf ⟨c, hb⟩ hn hsub
    have hp : 0 < sInf (S Ωᶜ) := hc.trans_le (le_csInf (hn.mono hsub) hb)
    refine ⟨he, ?_, ?_⟩
    · have h := one_div_le_one_div_of_le hp he
      rw [one_div, one_div] at h
      exact h
    · apply Real.exp_le_exp.mpr
      simp only [OMA.S_mo_263082.condenserCap, div_inv_eq_mul, neg_one_mul, neg_le_neg_iff]
      exact he
  · intro n a b f z w MA m Mf δ hz hm hw hf hd hdist
    rw [norm_mul, norm_div, norm_div, mul_comm (Mf / δ)]
    exact mul_le_mul (div_le_div₀ ((norm_nonneg _).trans hz) hz hm hw)
      (div_le_div₀ ((norm_nonneg _).trans hf) hf hd hdist)
      (by positivity) (div_nonneg ((norm_nonneg _).trans hz) hm.le)
