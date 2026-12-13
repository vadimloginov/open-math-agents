import OMAStatements.S_mo_484101
import Mathlib

-- Problem: mo-484101
-- Upstream: https://mathoverflow.net/questions/484101
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_484101

theorem iterate (m : ℕ) (f : Fin m → ℂ) (g : Fin (m + 1) → ℂ)
    (h : g 0 = 1) (step : ∀ k : Fin m, g k.succ = g k.castSucc * f k) :
    g (Fin.last m) = ∏ k, f k := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    exact (step (Fin.last m)).trans (congrArg (· * f (Fin.last m))
      (ih (fun k => f k.castSucc) (fun k => g k.castSucc) h (fun k => step k.castSucc)))

end OMA.Aux_mo_484101

theorem OMA.solution : type_of% @OMA.S_mo_484101.main := by
  constructor
  · intro ξ s φ hc he t ht
    let a : ℝ := ξ ^ 2 / 2
    let F := fun x : ℝ => φ x * Complex.exp (↑(a * (x - s)) : ℂ)
    have hF : Continuous F := by unfold F; fun_prop
    have hd : ∀ x ∈ Set.Ico s t, HasDerivWithinAt F 0 (Set.Ici x) x := by
      intro x hx
      have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s x)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
      have hp : HasDerivWithinAt φ (-(a : ℂ) * φ x) (Set.Ici x) x := by
        apply ((hi.const_mul (-(a : ℂ))).add_const (φ s)).hasDerivWithinAt.congr_of_mem
        · intro y hy
          exact sub_eq_iff_eq_add.mp (he y (hx.1.trans hy))
        · exact Set.self_mem_Ici
      have hdexp := (((hasDerivAt_id' x).sub_const s).const_mul a).ofReal_comp.cexp
      convert hp.mul hdexp.hasDerivWithinAt using 1 <;> try rfl
      push_cast
      ring
    have h := constant_of_has_deriv_right_zero hF.continuousOn hd t ⟨ht, le_rfl⟩
    simp [F] at h
    rw [Complex.exp_neg, ← div_eq_mul_inv, eq_div_iff (Complex.exp_ne_zero _)]
    simpa [a] using h
  · intro m times ξ Φ h step
    exact OMA.Aux_mo_484101.iterate m _ Φ h step
