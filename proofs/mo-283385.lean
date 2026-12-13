import OMAStatements.S_mo_283385
import Mathlib

-- Problem: mo-283385
-- Upstream: https://mathoverflow.net/questions/283385
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_283385.main := by
  intro α lam R Φ ha hb hr
  obtain ⟨r, s, hr, hs, hrs, hR, hS⟩ := hr
  have eq (x : ℝ) (hx : 0 < x) (h : R x ≠ 0) :
      deriv Φ 0 = (x : ℂ) * (α * Φ 0) := by
    have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    apply mul_left_cancel₀ h
    linear_combination -(x : ℂ) * hb x hx - R x * deriv Φ 0 * (mul_inv_cancel₀ hn)
  have hz : ((r : ℂ) - s) * (α * Φ 0) = 0 := by
    rw [sub_mul, ← eq r hr hR, ← eq s hs hS, sub_self]
  have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hrs)))).resolve_left ha
  have hd : deriv Φ 0 = 0 := by rw [eq r hr hR, h0, mul_zero, mul_zero]
  refine ⟨h0, hd, ?_⟩
  intro hΦ hΦ' hode t
  let L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (-lam • ContinuousLinearMap.fst ℂ ℂ ℂ)
  have he : (fun x => (Φ x, deriv Φ x)) = (fun _ : ℝ => (0 : ℂ × ℂ)) := by
    apply ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ)
      (t₀ := 0) (fun _ => L.lipschitz.lipschitzOnWith)
    · intro x
      refine ⟨?_, Set.mem_univ _⟩
      have hx : deriv (deriv Φ) x = -lam * Φ x := by
        rw [neg_mul, ← add_eq_zero_iff_eq_neg]
        exact hode x
      exact (hΦ x).hasDerivAt.prodMk (hx ▸ (hΦ' x).hasDerivAt :
        HasDerivAt (deriv Φ) (-lam * Φ x) x)
    · intro x
      exact ⟨by simpa using (hasDerivAt_const x (0 : ℂ × ℂ)), Set.mem_univ _⟩
    · exact Prod.ext h0 hd
  exact congrArg Prod.fst (congrFun he t)
