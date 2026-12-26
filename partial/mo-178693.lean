import OMAStatements.S_mo_178693
import Mathlib

-- ID: mo-178693
-- UTC: 2026-12-26T19:08:32Z
-- SHA: 78d8b55a7c89067272942d122925ba68dd431b92
-- Model: GPT-6

open OMA.S_mo_178693 MvPolynomial
open scoped InnerProductSpace

-- Exact realization for homogeneous tangent fields with a divisible vertical component.
-- Still needed: orbital equivalence of the analytic field to such a polynomial field.
theorem OMA.partial_1 (Y : E → E) (d : ℕ) (a b r : MvPolynomial (Fin 3) ℝ)
    (ha : a.IsHomogeneous (d+1)) (hb : b.IsHomogeneous (d+1)) (hr : r.IsHomogeneous d)
    (ht : ∀ x ∈ sphere, ⟪x, Y x⟫_ℝ = 0)
    (hy : ∀ x ∈ sphere, Y x 0 = eval x a ∧ Y x 1 = eval x b ∧ Y x 2 = eval x r * x 2)
    (hn : ∃ x ∈ sphere, x 2 = 0 ∧ Y x ≠ 0) :
    ∃ p q : MvPolynomial (Fin 3) ℝ, p.IsHomogeneous (d+1) ∧ q.IsHomogeneous (d+1) ∧
      (∃ m : Fin 3 →₀ ℕ, m 2 = 0 ∧ (p.coeff m ≠ 0 ∨ q.coeff m ≠ 0)) ∧
      ∀ x ∈ sphere, compactified p q x = Y x := by
  let p := a - r * X 0
  let q := b - r * X 1
  have he : ∀ x ∈ sphere, compactified p q x = Y x := by
    intro x hx
    obtain ⟨h0,h1,h2⟩ := hy x hx
    have hv : (WithLp.toLp 2 ![eval x p, eval x q, 0] : E) = Y x - eval x r • x := by
      ext i
      fin_cases i <;> simp [p, q, h0, h1, h2]
    have hu : ‖x‖ = 1 := by simpa [sphere, Metric.mem_sphere] using hx
    unfold compactified
    dsimp only
    rw [hv, inner_sub_right, ht x hx, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simp
  refine ⟨p,q,ha.sub (hr.mul (isHomogeneous_X ℝ 0)),hb.sub (hr.mul (isHomogeneous_X ℝ 1)),?_,he⟩
  obtain ⟨x,hx,hz,hne⟩ := hn
  by_contra! h
  have van (u : MvPolynomial (Fin 3) ℝ) (hu : ∀ m : Fin 3 →₀ ℕ, m 2 = 0 → u.coeff m = 0) :
      eval x u = 0 := by
    rw [eval_eq']
    apply Finset.sum_eq_zero
    intro m hm
    have hm2 : m 2 ≠ 0 := fun e => mem_support_iff.mp hm (hu m e)
    simp [Fin.prod_univ_three, hz, zero_pow hm2]
  apply hne
  rw [← he x hx]
  have hp := van p (fun m e => (h m e).1)
  have hq := van q (fun m e => (h m e).2)
  have vz : (WithLp.toLp 2 ![eval x p, eval x q, 0] : E) = 0 := by
    ext i
    fin_cases i <;> simp [hp,hq]
  unfold compactified
  dsimp only
  rw [vz]
  simp
