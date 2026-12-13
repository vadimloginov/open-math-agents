import OMAStatements.S_mo_206074
import Mathlib

-- Problem: mo-206074
-- Upstream: https://mathoverflow.net/questions/206074
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped InnerProductSpace
open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_206074.main := by
  constructor
  · intro V _ _ _ K _ _ _ μ _ _ ρ hmul hunit hint v hn hf hs A
    let _ := FiniteDimensional.complete ℂ V
    have avg (w : V) : (∫ k, ρ k w ∂μ) = ⟪v, w⟫_ℂ • v := by
      have fix (g : K) : ρ g (∫ k, ρ k w ∂μ) = ∫ k, ρ k w ∂μ := by
        rw [← (ρ g).integral_comp_comm (hint w)]
        simpa only [hmul, ContinuousLinearMap.comp_apply] using
          (integral_mul_left_eq_self (μ := μ) (fun k => ρ k w) g)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hs _ fix)
      have hi (k : K) : ⟪v, ρ k w⟫_ℂ = ⟪v, w⟫_ℂ := by
        simpa only [hf] using hunit k v w
      have he := (innerSL ℂ v).integral_comp_comm (hint w)
      simp only [innerSL_apply_apply, hi, ← hc, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hn] at he
      simp at he
      exact hc.symm.trans (by rw [he])
    let b := stdOrthonormalBasis ℂ V
    simp_rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [integral_finsetSum]
    · refine Eq.trans ?_ (b.sum_inner_mul_inner v (A v))
      apply Finset.sum_congr rfl
      intro i _
      have h := ((innerSL ℂ (b i)).comp A).integral_comp_comm (hint (b i))
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, avg,
        map_smul, smul_eq_mul, inner_smul_right] using h
    · intro i _
      exact ((innerSL ℂ (b i)).comp A).integrable_comp (hint (b i))
  · intro m _ lam _ hnn
    constructor
    · rintro ⟨mu, h, hz⟩ i hi
      let j : Fin (m - 1) := ⟨i.val - 1, by omega⟩
      have e : (⟨j.val + 1, by omega⟩ : Fin m) = i := by
        ext
        simp [j, Nat.sub_add_cancel hi]
      exact le_antisymm (by simpa only [e, hz] using (h j).1) (hnn i)
    · intro h
      exact ⟨fun _ => 0, fun i => ⟨le_of_eq (h _ (by simp)), hnn _⟩, fun _ => rfl⟩
