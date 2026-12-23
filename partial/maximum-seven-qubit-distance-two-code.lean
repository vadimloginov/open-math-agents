import OMAStatements.S_maximum_seven_qubit_distance_two_code
import Mathlib
-- ID: maximum-seven-qubit-distance-two-code
-- UTC: 2026-12-23T17:19:39Z
-- SHA: 21de5da5e3aa6d14c1b76d195aa945a2be039c04
-- Upstream main: 4959691301938946abdfd641e4f0c7ec5c9c71cb
-- Model: GPT-6
-- It remains to construct or exclude a rank-25 orthogonal projector.
open OMA.S_maximum_seven_qubit_distance_two_code

theorem OMA.partial_1 (P : CodeOp) (hp : P * P = P) :
    detects P ↔ ∀ j A, ∃ c : ℂ, P * atSite j A * P = c • P := by
  refine ⟨?_, fun h j A _ => h j A⟩
  intro h j A
  obtain ⟨x, hx⟩ := h j pauliX (.inl rfl)
  obtain ⟨y, hy⟩ := h j pauliY (.inr (.inl rfl))
  obtain ⟨z, hz⟩ := h j pauliZ (.inr (.inr rfl))
  let a := (A 0 0 + A 1 1) / 2
  let b := (A 0 1 + A 1 0) / 2
  let c := (A 0 1 - A 1 0) * Complex.I / 2
  let d := (A 0 0 - A 1 1) / 2
  have dec : atSite j A = a • (1 : CodeOp) + b • atSite j pauliX +
      c • atSite j pauliY + d • atSite j pauliZ := by
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      atSite, Matrix.of_apply]
    by_cases e : ∀ k : Fin 7, k ≠ j → u k = v k
    · have eq : u = v ↔ u j = v j := ⟨fun t => congrFun t j, fun t =>
        funext fun k => if hk : k = j then hk.symm ▸ t else e k hk⟩
      simp only [if_pos e, eq]
      generalize u j = i
      generalize v j = k
      fin_cases i <;> fin_cases k <;>
        simp [pauliX, pauliY, pauliZ, a, b, c, d] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    · have ne : u ≠ v := fun t => e fun k _ => congrFun t k
      simp [e, ne]
  refine ⟨a + b*x + c*y + d*z, ?_⟩
  rw [dec]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    hp, hx, hy, hz, smul_smul, add_smul]

#print axioms OMA.partial_1
