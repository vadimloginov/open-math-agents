import OMAStatements.S_mo_275273
import Mathlib

-- Problem: mo-275273
-- Upstream: https://mathoverflow.net/questions/275273
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_275273

namespace OMA.Aux_mo_275273

lemma coord (n : ℕ) (R g : ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun s => radialSol n R g (Function.update x i s)) t = t / n := by
  let c := ∑ j ∈ Finset.univ.erase i, x j ^ 2
  have he : (fun s => radialSol n R g (Function.update x i s)) =
      fun s => (c + s ^ 2 - R ^ 2) / (2 * (n : ℝ)) + g - R / n := by
    funext s
    unfold radialSol
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    have hc : (∑ j ∈ Finset.univ.erase i, Function.update x i s j ^ 2) = c := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hc]
  rw [he]
  have h := (((((hasDerivAt_id' t).pow 2).const_add c).sub_const (R ^ 2)).div_const
    (2 * (n : ℝ))).add_const g
  refine (h.sub_const (R / n)).deriv.trans ?_
  ring

end OMA.Aux_mo_275273

open OMA.Aux_mo_275273

theorem OMA.solution : type_of% @OMA.S_mo_275273.main := by
  intro n R g hn hR
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp_rw [coord]
    have hd (t : ℝ) : deriv (fun s : ℝ => s / n) t = 1 / n :=
      ((hasDerivAt_id' t).div_const (n : ℝ)).deriv
    simp_rw [hd]
    simp [hn'.ne']
  · intro x hx
    simp_rw [coord, div_mul_div_comm, ← sq, ← Finset.sum_div]
    unfold radialSol
    rw [hx]
    field_simp
    ring
  · intro x hx
    unfold radialSol radialVel
    rw [hx]
    ring
  · intro h2 hg r hr
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have ha : (0 : ℝ) ≤ (n - 1 : ℝ) / n := div_nonneg (by linarith) hn'.le
    have hs := Real.sq_sqrt ha
    unfold radialVel
    apply lt_of_lt_of_le (b := -((n : ℝ) - 1) / r + 2 * Real.sqrt (((n : ℝ) - 1) / n) - r / n)
    · linarith
    have he : (n : ℝ) * Real.sqrt (((n : ℝ) - 1) / n) ^ 2 = n - 1 := by
      rw [hs]
      field_simp
    field_simp
    nlinarith [sq_nonneg (r - n * Real.sqrt (((n : ℝ) - 1) / n)),
      congrArg (fun z : ℝ => (n : ℝ) * z) he]
  · intro h2 hg
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    let a := ((n : ℝ) - 1) / n
    have ha : 0 < a := div_pos (by linarith) hn'
    have hp := Real.sqrt_pos.2 ha
    change 2 * Real.sqrt a ≤ g at hg
    have hg' : 0 < g := by linarith
    have hd : 0 ≤ g ^ 2 - 4 * a := by
      nlinarith [Real.sq_sqrt ha.le, sq_le_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt a) hg'.le |>.2 hg]
    let y := (g + Real.sqrt (g ^ 2 - 4 * a)) / 2
    have hy : 0 < y := by unfold y; positivity
    have eq : y ^ 2 - g * y + a = 0 := by
      unfold y
      nlinarith [Real.sq_sqrt hd]
    refine ⟨n * y, mul_pos hn' hy, ?_⟩
    unfold a at eq
    unfold radialVel
    rw [mul_div_cancel_left₀ _ hn'.ne']
    field_simp at eq ⊢
    linarith
