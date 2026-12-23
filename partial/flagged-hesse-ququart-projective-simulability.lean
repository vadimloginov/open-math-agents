import OMAStatements.S_flagged_hesse_ququart_projective_simulability
import Mathlib
-- ID: flagged-hesse-ququart-projective-simulability
-- UTC: 2026-12-23T20:37:38Z
-- SHA: 1ce28303ed0d895e2727d51f9e94d17f46d2c45e
-- Model: GPT-6
open OMA.S_flagged_hesse_ququart_projective_simulability
open Matrix
open scoped ComplexOrder
-- The construction covers low visibility. The implication above 1/4 remains open.
theorem OMA.partial_1 {N : ℕ} (hN : 1 ≤ N) (E : Fin N → M4) (h : IsPOVM E)
    (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/4) :
    IsProjSimulable (depolarize v E) := by
  classical
  let d := fun a => (h.1 a).1.eigenvalues
  let U := fun a => Unitary.conjStarAlgAut ℂ M4 (h.1 a).1.eigenvectorUnitary
  let D := fun i : Fin 4 => (Matrix.single i i (1 : ℂ) : M4)
  have spec (a : Fin N) : (∑ i, (d a i : ℂ) • U a (D i)) = E a := by
    simp_rw [← map_smul, ← map_sum]
    refine Eq.trans (congrArg (U a) ?_) (h.1 a).1.spectral_theorem.symm
    ext i j
    by_cases hij : i = j
    · subst j; simp [D, Matrix.sum_apply, Matrix.single_apply, d]
    · simp [D, Matrix.sum_apply, Matrix.single_apply, hij]
      apply Finset.sum_eq_zero; intro k _; split <;> grind
  let q := fun a => (∑ i, d a i) / 4
  have qt (a) : (q a : ℂ) = (E a).trace / 4 := by
    rw [(h.1 a).1.trace_eq_sum_eigenvalues]
    simp [q,d]
  have qs : ∑ a, q a = 1 := by
    apply Complex.ofReal_injective
    simp_rw [Complex.ofReal_sum, qt, ← Finset.sum_div, ← Matrix.trace_sum, h.2]
    norm_num
  let J := Option (Fin N × Fin 4)
  let r : J → ℝ := fun j => match j with
    | none => 1 - 4*v
    | some (a,i) => v * d a i
  let Q : J → M4 := fun j => match j with
    | none => 0
    | some (a,i) => U a (D i)
  let f : J → Fin N := fun j => match j with
    | none => ⟨0,hN⟩
    | some (a,_) => a
  have rs : ∑ j, r j = 1 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    change 1 - 4*v + (∑ a, ∑ i, v * d a i) = 1
    simp only [← Finset.mul_sum]
    simp only [q, ← Finset.sum_div] at qs
    rw [show (∑ a, ∑ i, d a i) = 4 by linarith]; ring
  have proj (j : J) : (Q j)ᴴ = Q j ∧ Q j * Q j = Q j := by
    cases j with
    | none => simp [Q]
    | some p =>
      obtain ⟨a,i⟩ := p
      change star (U a (D i)) = U a (D i) ∧ U a (D i) * U a (D i) = U a (D i)
      rw [← map_star, ← map_mul]
      simp [D, Matrix.star_eq_conjTranspose, Matrix.single_mul_single_same]
  have first (a) : (∑ j, (r j : ℂ) • (if f j = a then Q j else 0)) = (v : ℂ) • E a := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp only [f,Q,r,ite_self, if_true, smul_zero, zero_add, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum, spec]
    · intro b _ hb; simp [f,hb]
    · simp
  have total : (∑ j, (r j : ℂ) • Q j) = (v : ℂ) • (1 : M4) := by
    conv => rhs; rw [← h.2, Finset.smul_sum]
    simp_rw [← first]
    rw [Finset.sum_comm]
    simp
  let P := fun (t : J × Fin N) (a : Fin N) =>
    (if f t.1 = a then Q t.1 else 0) + (if t.2 = a then 1 - Q t.1 else 0)
  let p := fun t : J × Fin N => r t.1 * q t.2
  let e := (Fintype.equivFin (J × Fin N)).symm
  have ps : ∑ t, p t = 1 := by
    simp [p, Fintype.sum_prod_type, ← Finset.mul_sum, qs, rs]
  have pos : 0 < Fintype.card (J × Fin N) := by
    exact Fintype.card_pos_iff.mpr ⟨none, ⟨0,hN⟩⟩
  refine ⟨_, fun i => p (e i), fun i => P (e i), pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply mul_nonneg
    · generalize (e i).1 = j
      cases j with
      | none => change 0 ≤ 1 - 4*v; linarith
      | some t => exact mul_nonneg hv ((h.1 t.1).eigenvalues_nonneg t.2)
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (h.1 _).eigenvalues_nonneg i) (by norm_num)
  · exact (e.sum_comp p).trans ps
  · intro i a
    have H := proj (e i).1
    simp only [P]
    split_ifs <;> simp [H.1, H.2, sub_mul, mul_sub]
  · intro i a b hab
    have H := proj (e i).1
    simp only [P]
    split_ifs <;> simp [H.2, sub_mul, mul_sub] <;> grind
  · intro i
    simp [P, Finset.sum_add_distrib]
  · intro a
    rw [e.sum_comp (fun t => (p t : ℂ) • P t a), Fintype.sum_prod_type]
    have aux (j : J) : (∑ b, (p (j,b) : ℂ) • P (j,b) a) =
        (r j : ℂ) • (if f j = a then Q j else 0) +
        (q a : ℂ) • ((r j : ℂ) • (1 - Q j)) := by
      simp only [p,P,Complex.ofReal_mul,smul_add,Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_smul, ← Finset.mul_sum, ← Complex.ofReal_sum, qs]
        simp
      · simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul, mul_comm]
    simp_rw [aux]
    rw [Finset.sum_add_distrib, first, ← Finset.smul_sum]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, total, ← Finset.sum_smul, ← Complex.ofReal_sum, rs, qt]
    simp [depolarize, sub_smul, smul_sub, smul_comm (↑v : ℂ)]

#print axioms OMA.partial_1
