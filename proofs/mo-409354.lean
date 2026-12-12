import OMAStatements.S_mo_409354
import Mathlib

-- Problem: mo-409354
-- Upstream: https://mathoverflow.net/questions/409354
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_409354

lemma root (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (h : a*b < c) :
    ∃ t : ℝ, a < t ∧ t^3 - a*t^2 + b*t - c = 0 := by
  let f := fun t : ℝ => t^3 - a*t^2 + b*t - c
  let u := a + |b| + c + 1
  have hu : 1 ≤ u := by unfold u; linarith [abs_nonneg b]
  have hau : a ≤ u := by unfold u; linarith [abs_nonneg b]
  have hfa : f a < 0 := by unfold f; linarith
  have hfu : 0 ≤ f u := by
    have hu2 : u ≤ u^2 := by nlinarith
    have hb : 0 ≤ |b| + b := by linarith [neg_le_abs b]
    have he : u - a = |b| + c + 1 := by unfold u; ring
    calc
      0 ≤ (|b| + b)*u + c*(u-1) + u := by
        have := sub_nonneg.mpr hu
        have : 0 ≤ u := by linarith
        positivity
      _ ≤ f u := by
        unfold f
        nlinarith [mul_le_mul_of_nonneg_left hu2 (sub_nonneg.mpr hau),
          congrArg (fun x => x*u) he]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hau
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0 : ℝ) ∈ Set.Icc (f a) (f u) from
      ⟨hfa.le, hfu⟩)
  exact ⟨t, lt_of_le_of_ne ht.1 (by rintro rfl; linarith), he⟩

end OMA.Aux_mo_409354

theorem OMA.solution : type_of% @OMA.S_mo_409354.main := by
  intro k r σ hk _ hs
  have hd : ∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - OMA.S_mo_409354.jacobianAtZero k r σ) =
        (z + 1) * (z ^ 3 + (σ + 1 : ℂ) * z ^ 2 +
          (σ * (1 + k - r) : ℂ) * z + (σ * k : ℂ)) := by
    intro z
    have hm : z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - OMA.S_mo_409354.jacobianAtZero k r σ =
        !![z, -1, 0, 0; σ*k, z+σ, -σ, 0; 0, -r, z+1, 0; 0, 0, 0, z+1] := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_409354.jacobianAtZero]
    rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three]
    rw [show (1 : Fin 4).succAbove 2 = 3 by decide]
    simp
    ring
  refine ⟨?_, hd, ?_⟩
  · intro x X Y Z
    constructor
    · rintro ⟨rfl, h, hY, hZ⟩
      simp at hY hZ
      subst Y Z
      simp [hs.ne', hk.ne'] at h
      exact ⟨h, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp
  intro hr
  have ha : 0 < σ + 1 := by positivity
  have h := (lt_div_iff₀ ha).mp (show 1 + k - r < k / (σ + 1) by linarith)
  obtain ⟨t, ht, he⟩ := OMA.Aux_mo_409354.root (σ+1) (σ*(1+k-r)) (σ*k)
    ha (by positivity) (by linarith [mul_lt_mul_of_pos_left h hs])
  have ec := congrArg Complex.ofReal he
  push_cast at ec
  let d : ℂ := t - (σ + 1 : ℂ)
  let q : ℂ := σ * (1 + k - r : ℂ) + t*d
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (d^2 - 4*q) (show 0 < 2 by decide)
  obtain ⟨v, hv, hp⟩ : ∃ v : ℂ, v^2 = d^2 - 4*q ∧ 0 ≤ v.re := by
    rcases le_total 0 w.re with h' | h'
    · exact ⟨w, hw, h'⟩
    · exact ⟨-w, by rw [neg_sq, hw], by simpa using h'⟩
  refine ⟨(d+v)/2, ?_, ?_⟩
  · rw [hd]
    apply mul_eq_zero_of_right
    dsimp [q, d] at hv ⊢
    linear_combination ((↑t + ((↑t - (↑σ + 1)) + v)/2)/4) * hv - ec
  · simp [d]
    linarith
