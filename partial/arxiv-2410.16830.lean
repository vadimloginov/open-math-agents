import OMAStatements.S_arxiv_2410_16830
import Mathlib

-- ID: arxiv-2410.16830
-- UTC: 2026-12-26T17:37:40Z
-- SHA: 52e5fda352201ce7817d3cb79b6256a4e22e0e16
-- Model: GPT-6
-- Multiplicative comparison for arbitrary events under the averaged law.
-- It controls perturbations of beta on scales o(1/n). Diameter estimates
-- for representative inverse temperatures are still needed.

open MeasureTheory
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.partial_1 (n : ℕ) (b c : ℝ) (P : SimpleGraph (Fin n) → Prop) :
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let E := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e
    let w := fun (a : ℝ) ω T => Real.exp (-a * E ω T)
    let avg := fun (a : ℝ) =>
      ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
        (∑ T ∈ trees.filter P, w a ω T) / (∑ T ∈ trees, w a ω T)
    avg b ≤ Real.exp (|b - c| * (n - 1 : ℕ)) * avg c := by
  intro trees E w avg
  by_cases ht : trees.Nonempty
  swap
  · simp [avg, Finset.not_nonempty_iff_eq_empty.mp ht]
  let K := Set.Icc (0 : Sym2 (Fin n) → ℝ) 1
  have pos (a : ℝ) (ω : Sym2 (Fin n) → ℝ) : 0 < ∑ T ∈ trees, w a ω T :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ht
  have cont (a : ℝ) (s : Finset (SimpleGraph (Fin n))) :
      Continuous (fun ω => ∑ T ∈ s, w a ω T) := by
    unfold w E
    fun_prop
  have integ (a : ℝ) : IntegrableOn (fun ω =>
      (∑ T ∈ trees.filter P, w a ω T) / (∑ T ∈ trees, w a ω T)) K volume :=
    ((cont a _).div (cont a _) (fun ω => (pos a ω).ne')).continuousOn.integrableOn_compact
      isCompact_Icc
  have cube : {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1} = K := by
    ext ω
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩
  unfold avg
  rw [cube, ← integral_const_mul]
  apply setIntegral_mono_on (integ b) ((integ c).const_mul _) measurableSet_Icc
  intro ω hω
  have bound (T : SimpleGraph (Fin n)) (h : T ∈ trees) :
      E ω T ∈ Set.Icc (0 : ℝ) (↑(n - 1 : ℕ)) := by
    have tree := (Finset.mem_filter.mp h).2
    have edge : (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet) =
        T.edgeFinset := by ext; simp
    have card := tree.card_edgeFinset
    rw [Fintype.card_fin] at card
    unfold E
    rw [edge]
    refine ⟨Finset.sum_nonneg (fun e _ => hω.1 e), ?_⟩
    calc
      _ ≤ ∑ _e ∈ T.edgeFinset, (1 : ℝ) := Finset.sum_le_sum (fun e _ => hω.2 e)
      _ = _ := by simp [show T.edgeFinset.card = n - 1 by omega]
  rw [← mul_div_assoc, div_le_div_iff₀ (pos b ω) (pos c ω), mul_assoc]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  apply Finset.sum_le_sum
  intro T hT
  have t := bound T (Finset.mem_filter.mp hT).1
  have u := bound U hU
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have d : |E ω U - E ω T| ≤ (↑(n - 1 : ℕ) : ℝ) :=
    abs_le.mpr ⟨by linarith [u.1,t.2], by linarith [u.2,t.1]⟩
  have z := mul_le_mul_of_nonneg_left d (abs_nonneg (b - c))
  rw [← abs_mul] at z
  linarith [(le_abs_self _).trans z]

