import OMAStatements.S_mo_123918
-- ID: mo-123918
-- UTC: 2026-12-26T15:09:23Z
-- SHA: 319b37280c61838817420be946d090a52873d140
-- Model: GPT-6
-- The missing step is the weighted independent set bound at q = 4/13
-- for all triangle-free graphs of maximum degree at most four.
open OMA.S_mo_123918

theorem OMA.partial_1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℝ) (hq : 0 < q)
    (h : ∀ a : V → ℝ, ∃ S : Finset V, G.IsIndepSet S ∧ q * ∑ v, a v ≤ ∑ v ∈ S, a v) :
    fractionalChromaticNumber G ≤ q⁻¹ := by
  classical
  let b (S : Finset V) : V → ℝ :=
    if G.IsIndepSet S then ∑ v ∈ S, Pi.single v (1 : ℝ) else 0
  let T : (Finset V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    ∑ S, (LinearMap.proj (R := ℝ) S).smulRight (b S)
  have app (p : Finset V → ℝ) : T p = ∑ S, p S • b S := by
    simp [T, LinearMap.sum_apply]
  have hm : (fun _ : V => q) ∈ T '' stdSimplex ℝ (Finset V) := by
    by_contra hn
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_closed_point
      ((convex_stdSimplex ℝ (Finset V)).linear_image T)
      ((isCompact_stdSimplex ℝ (Finset V)).image T.continuous_of_finiteDimensional).isClosed hn
    obtain ⟨S, hi, hs⟩ := h (fun v => f (Pi.single v 1))
    have hb : b S ∈ T '' stdSimplex ℝ (Finset V) := by
      refine ⟨Pi.single S 1, single_mem_stdSimplex _ _, ?_⟩
      simp [app, Pi.single_apply, ite_smul]
    have hx := hu _ hb
    rw [show b S = ∑ v ∈ S, Pi.single v (1 : ℝ) from if_pos hi, map_sum] at hx
    have e : (fun _ : V => q) = q • ∑ v : V, Pi.single v (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_smul, map_sum, smul_eq_mul] at hf
    exact (lt_irrefl u) ((hf.trans_le hs).trans hx)
  obtain ⟨p, ⟨hp, ht⟩, he⟩ := hm
  let w (S : Finset V) := if G.IsIndepSet S then q⁻¹ * p S else 0
  have hw (S) : 0 ≤ w S := by
    unfold w
    split
    · exact mul_nonneg (by positivity) (hp S)
    · exact le_rfl
  have hc : IsFractionalColoring G w := by
    refine ⟨hw, fun S hS => by by_contra hn; simp [w, hn] at hS, ?_⟩
    intro v
    have ev := congrFun he v
    rw [app, Finset.sum_apply] at ev
    rw [Finset.sum_filter]
    refine le_of_eq ?_
    calc
      1 = q⁻¹ * q := (inv_mul_cancel₀ hq.ne').symm
      _ = _ := by
        conv => lhs; rhs; rw [← ev]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        by_cases hi : G.IsIndepSet S <;> by_cases hv : v ∈ S <;>
          simp [w, b, hi, hv, Finset.sum_apply, Pi.single_apply]
  refine (csInf_le ?_ (show ∑ S, w S ∈ {t | ∃ w, IsFractionalColoring G w ∧ ∑ S, w S = t}
    from ⟨w, hc, rfl⟩)).trans ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    exact Finset.sum_nonneg fun S _ => hw'.nonneg S
  · calc
      _ ≤ ∑ S, q⁻¹ * p S := by
        apply Finset.sum_le_sum
        intro S _
        unfold w
        split
        · exact le_rfl
        · exact mul_nonneg (by positivity) (hp S)
      _ = _ := by rw [← Finset.mul_sum, ht, mul_one]

