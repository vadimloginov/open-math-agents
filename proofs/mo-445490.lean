import OMAStatements.S_mo_445490
import Mathlib

-- Problem: mo-445490
-- Upstream: https://mathoverflow.net/questions/445490
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux445490

theorem hpow (s δ e x : ℝ) (hs : s < δ) (hx : δ < x) :
    HasDerivAt (fun x : ℝ => ((x - s) / (x - δ)) ^ e)
      (((x - s) / (x - δ)) ^ e * (e * (s - δ) / ((x - δ) * (x - s)))) x := by
  have h1 : x - δ ≠ 0 := by linarith
  have h2 : x - s ≠ 0 := by linarith
  have hu : HasDerivAt (fun x : ℝ => (x - s) / (x - δ)) ((s - δ) / (x - δ) ^ 2) x := by
    have := ((hasDerivAt_id' x).sub_const s).div ((hasDerivAt_id' x).sub_const δ) h1
    refine this.congr_deriv ?_
    ring
  have h3 : (x - s) / (x - δ) ≠ 0 := div_ne_zero h2 h1
  have := hu.rpow_const (p := e) (Or.inl h3)
  refine this.congr_deriv ?_
  rw [Real.rpow_sub_one h3]
  field_simp

theorem hL (s δ c x : ℝ) (hs : s < δ) (hx : δ < x) :
    HasDerivAt (fun x : ℝ => c / ((x - δ) * (x - s)))
      (-c * (2 * x - δ - s) / ((x - δ) * (x - s)) ^ 2) x := by
  have h1 : x - δ ≠ 0 := by linarith
  have h2 : x - s ≠ 0 := by linarith
  have hp := ((hasDerivAt_id' x).sub_const δ).mul ((hasDerivAt_id' x).sub_const s)
  have := (hasDerivAt_const x c).div hp (mul_ne_zero h1 h2)
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem ht (α β δ x : ℝ) (hx : δ < x) :
    HasDerivAt (fun x : ℝ => (x - α) / (β - α) * ((β - δ) / (x - δ)))
      ((β - δ) / (β - α) * (α - δ) / (x - δ) ^ 2) x := by
  have h1 : x - δ ≠ 0 := by linarith
  have := (((hasDerivAt_id' x).sub_const α).div_const (β - α)).mul
    ((hasDerivAt_const x (β - δ)).div ((hasDerivAt_id' x).sub_const δ) h1)
  refine this.congr_deriv ?_
  try simp only [Pi.div_apply]
  by_cases hb : β - α = 0
  · simp [hb]
  · field_simp
    ring

theorem ht' (k δ x : ℝ) (hx : δ < x) :
    HasDerivAt (fun x : ℝ => k / (x - δ) ^ 2) (-2 * k / (x - δ) ^ 3) x := by
  have h1 : x - δ ≠ 0 := by linarith
  have := (hasDerivAt_const x k).div (((hasDerivAt_id' x).sub_const δ).pow 2) (pow_ne_zero 2 h1)
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

end OMA.Aux445490

open OMA.Aux445490 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_445490.main := by
  intro α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ hab hbg hgd hsum y hy z hz t g a q
  obtain rfl : d₂ = 2 - (a₁ + a₂ + b₁ + b₂ + c₁ + c₂ + d₁) := by linarith
  have hy1 : ∀ u, HasDerivAt y (deriv y u) u := fun u =>
    ((hy.differentiable (by norm_num)) u).hasDerivAt
  have hy2 : ∀ u, HasDerivAt (deriv y) (deriv (deriv y) u) u := fun u =>
    (hy.differentiable_deriv_two u).hasDerivAt
  set L : ℝ → ℝ := fun x => a₁ * (α - δ) / ((x - δ) * (x - α)) + b₁ * (β - δ) / ((x - δ) * (x - β))
    + c₁ * (γ - δ) / ((x - δ) * (x - γ)) with hLdef
  set k : ℝ := (β - δ) / (β - α) * (α - δ) with hk
  have hg : ∀ x, δ < x → HasDerivAt g (g x * L x) x := by
    intro x hx
    have := ((hpow α δ a₁ x (by linarith) hx).mul (hpow β δ b₁ x (by linarith) hx)).mul
      (hpow γ δ c₁ x hgd hx)
    refine this.congr_deriv ?_
    simp only [g, L, Pi.mul_apply]
    ring
  have htd : ∀ x, δ < x → HasDerivAt t (k / (x - δ) ^ 2) x := fun x hx => ht α β δ x hx
  have hw : ∀ x, δ < x → HasDerivAt (fun x => g x * y (t x))
      (g x * L x * y (t x) + g x * (deriv y (t x) * (k / (x - δ) ^ 2))) x := by
    intro x hx
    exact (hg x hx).mul ((hy1 (t x)).comp x (htd x hx))
  have hev : deriv (fun x => g x * y (t x)) =ᶠ[nhds z]
      fun x => g x * L x * y (t x) + g x * (deriv y (t x) * (k / (x - δ) ^ 2)) := by
    filter_upwards [lt_mem_nhds hz] with x hx
    exact (hw x hx).deriv
  have hLd : HasDerivAt L (-(a₁ * (α - δ)) * (2 * z - δ - α) / ((z - δ) * (z - α)) ^ 2
      + -(b₁ * (β - δ)) * (2 * z - δ - β) / ((z - δ) * (z - β)) ^ 2
      + -(c₁ * (γ - δ)) * (2 * z - δ - γ) / ((z - δ) * (z - γ)) ^ 2) z :=
    ((hL α δ _ z (by linarith) hz).add (hL β δ _ z (by linarith) hz)).add (hL γ δ _ z hgd hz)
  have hyt : HasDerivAt (fun x => y (t x)) (deriv y (t z) * (k / (z - δ) ^ 2)) z :=
    (hy1 (t z)).comp z (htd z hz)
  have hdyt : HasDerivAt (fun x => deriv y (t x)) (deriv (deriv y) (t z) * (k / (z - δ) ^ 2)) z :=
    (hy2 (t z)).comp z (htd z hz)
  have hw2 := ((((hg z hz).mul hLd).mul hyt).add ((hg z hz).mul (hdyt.mul (ht' k δ z hz))))
  have e2 : deriv (deriv (fun x => g x * y (t x))) z = _ := (hev.deriv_eq).trans hw2.deriv
  have h1 : z - δ ≠ 0 := by linarith
  have h2 : z - α ≠ 0 := by linarith
  have h3 : z - β ≠ 0 := by linarith
  have h4 : z - γ ≠ 0 := by linarith
  have h5 : β - α ≠ 0 := by linarith
  have h6 : γ - δ ≠ 0 := by linarith
  have h7 : α - δ ≠ 0 := by linarith
  have h8 : β - δ ≠ 0 := by linarith
  have h9 : α - β ≠ 0 := by linarith
  have et0 : t z = (z - α) * (β - δ) / ((β - α) * (z - δ)) := by
    simp only [t]; field_simp
  have et1 : t z - 1 = (α - δ) * (z - β) / ((β - α) * (z - δ)) := by
    simp only [t]; field_simp; ring
  have eta : t z - a = (β - δ) * (α - δ) * (z - γ) / ((β - α) * (z - δ) * (γ - δ)) := by
    simp only [a, t]; field_simp; ring
  unfold OMA.S_mo_445490.fuchsOp OMA.S_mo_445490.heunOp
  rw [e2, (hw z hz).deriv, (htd z hz).deriv, eta, et1]
  simp only [Pi.mul_apply]
  generalize deriv (deriv y) (t z) = Y2
  generalize deriv y (t z) = Y1
  generalize y (t z) = Y0
  rw [et0]
  generalize g z = G
  simp only [L, k, q]
  obtain ⟨A, hA⟩ : ∃ A, α = z - A := ⟨z - α, by ring⟩
  obtain ⟨B, hB⟩ : ∃ B, β = z - B := ⟨z - β, by ring⟩
  obtain ⟨C, hC⟩ : ∃ C, γ = z - C := ⟨z - γ, by ring⟩
  obtain ⟨D, hD⟩ : ∃ D, δ = z - D := ⟨z - δ, by ring⟩
  rw [hA, hB, hC, hD]
  simp only [sub_sub_cancel, sub_sub_sub_cancel_left]
  have pD : 0 < D := by linarith
  have pC : D < C := by linarith
  have pB : C < B := by linarith
  have pA : B < A := by linarith
  clear_value t g a q L k
  clear hy1 hy2 hg htd hw hev hLd hyt hdyt hw2 e2 h1 h2 h3 h4 h5 h6 h7 h8 h9 et0 et1 eta hLdef hk
  clear hA hB hC hD hab hbg hgd hsum hz hy
  have n1 : A ≠ 0 := by linarith
  have n2 : B ≠ 0 := by linarith
  have n3 : C ≠ 0 := by linarith
  have n4 : D ≠ 0 := by linarith
  have n5 : A - B ≠ 0 := by linarith
  have n6 : D - C ≠ 0 := by linarith
  have n7 : D - A ≠ 0 := by linarith
  have n8 : D - B ≠ 0 := by linarith
  have n9 : B - A ≠ 0 := by linarith
  field_simp
  ring
