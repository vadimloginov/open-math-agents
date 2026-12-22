import OMAStatements.S_mo_315246
import Mathlib

-- ID: mo-315246
-- UTC: 2026-12-22T18:12:03Z
-- Source: 7681b953e0a4800886451ff44466b0db54d6a5c3
-- Local statement: e6eb2571b6dff4d679741992db0169d5b8eb0a7d
-- Model: GPT-6
-- A chart obstruction to any parallel metric. Still needed is a compact
-- higher-genus example with straight Weyl symbols exhibiting the obstruction.
open OMA.S_mo_315246

theorem OMA.partial_1 {X : Type} [TopologicalSpace X] {A : Atlas 2 X}
    {Γ : Symbols X} (a : X)
    (h : ¬ ∃ f : Point 2 → ℝ, ∀ u ∈ (A a).target, ∀ i,
      partialAt f u i = 2 * (Γ a u 0 i 0 + Γ a u 1 i 1)) :
    ¬ Riemannian A Γ := by
  rintro ⟨g, hg, hp⟩
  apply h
  let d := fun v => g a v 0 0 * g a v 1 1 - g a v 0 1 * g a v 1 0
  refine ⟨fun v => Real.log (d v), ?_⟩
  intro u hu i
  have hd : d u ≠ 0 := by
    simpa [d, Matrix.det_fin_two] using (hg.2.1 a u hu).det_pos.ne'
  have D (j k : Fin 2) := ((hg.1 a j k).contDiffAt
    ((A a).open_target.mem_nhds hu)).differentiableAt (by simp)
  have L := ((((D 0 0).hasFDerivAt.mul (D 1 1).hasFDerivAt).sub
    ((D 0 1).hasFDerivAt.mul (D 1 0).hasFDerivAt)).log hd).fderiv
  have P (j k : Fin 2) := hp a u hu i j k
  simp only [covariant, partialAt, Fin.sum_univ_two] at P
  simp only [Pi.sub_apply, Pi.mul_apply] at L
  unfold partialAt d
  unfold d at hd
  rw [L, smul_apply, smul_eq_mul, inv_mul_eq_div, div_eq_iff hd]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    smul_apply, smul_eq_mul]
  linear_combination g a u 1 1 * P 0 0 + g a u 0 0 * P 1 1 -
    g a u 1 0 * P 0 1 - g a u 0 1 * P 1 0
