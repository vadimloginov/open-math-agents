import OMAStatements.S_optimal_qutrit_projective_simulability
import Mathlib
-- ID: optimal-qutrit-projective-simulability
-- UTC: 2026-12-23T18:24:10Z
-- SHA: 003ff76d1f6f34d599b2f800ece341d72e8b55d7
-- Model: GPT-6
-- It remains to simulate weighted rank-one measurements at the stated c.
open Matrix Finset Unitary
open scoped ComplexOrder
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

set_option maxHeartbeats 1000000 in
theorem OMA.partial_1 (r : ℝ)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (w : I → ℝ) (Q : I → M),
      (∀ i, 0 ≤ w i) → (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i ∧ (Q i).trace = 1) →
      ∑ i, (w i : ℂ) • Q i = 1 →
      ∃ (L : ℕ) (p : Fin L → ℝ) (P : I → Fin L → M),
        0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
        (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
        (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
        (∀ l, ∑ a, P a l = 1) ∧
        ∀ a, (r : ℂ) • ((w a : ℂ) • Q a) + ((1 - r : ℝ) : ℂ) •
          (((w a : ℂ) / 3) • (1 : M)) = ∑ l, (p l : ℂ) • P a l)
    (N : ℕ) (hn : 1 ≤ N) (E : Fin N → M)
    (hp : ∀ a, (E a).PosSemidef) (hs : ∑ a, E a = 1) :
      ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin N → Fin L → M),
        0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
        (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
        (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
        (∀ l, ∑ a, P a l = 1) ∧
        ∀ a, (r : ℂ) • E a + ((1 - r : ℝ) : ℂ) • (((E a).trace / 3) • (1 : M)) =
          ∑ l, (p l : ℂ) • P a l := by
  classical
  let : NeZero N := ⟨by omega⟩
  let w (a : Fin N × Fin 3) := (hp a.1).1.eigenvalues a.2
  let U (a : Fin N) := (hp a).1.eigenvectorUnitary
  let F (a : Fin N) := conjStarAlgAut ℂ M (U a)
  let Q (a : Fin N × Fin 3) := F a.1 (Matrix.single a.2 a.2 1)
  have hQ (a) : (Q a)ᴴ = Q a ∧ Q a * Q a = Q a ∧ (Q a).trace = 1 := by
    unfold Q
    refine ⟨?_, ?_, ?_⟩
    · rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose,
        conjTranspose_single, star_one]
    · rw [← map_mul, single_mul_single_same, one_mul]
    · unfold F
      rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul,
        trace_single_eq_same]
  have dec (a : Fin N) : ∑ i : Fin 3, (w (a,i) : ℂ) • Q (a,i) = E a := by
    refine Eq.trans ?_ (hp a).1.spectral_theorem.symm
    change ∑ i : Fin 3, (w (a,i) : ℂ) • F a (Matrix.single i i 1) = F a _
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, diagonal_apply, w, ite_and]
  have tr (a : Fin N) : ∑ i : Fin 3, (w (a,i) : ℂ) = (E a).trace := by
    simpa only [trace_sum, trace_smul, (hQ _).2.2, smul_eq_mul, mul_one]
      using congrArg Matrix.trace (dec a)
  obtain ⟨L,p,P,hL,hp',sp,hP,ho,sP,eq⟩ := h (Fin N × Fin 3) w Q
    (fun a => (hp a.1).eigenvalues_nonneg _) hQ (by rw [Fintype.sum_prod_type]; simp_rw [dec, hs])
  refine ⟨L,p,fun a l => ∑ i, P (a,i) l,hL,hp',sp,?_,?_,?_,?_⟩
  · intro a l
    constructor
    · rw [conjTranspose_sum]
      exact sum_congr rfl fun i _ => (hP _ _).1
    · rw [Matrix.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Matrix.mul_sum, sum_eq_single i]
      · exact (hP _ _).2
      · exact fun j _ hj => ho _ _ _ (by simp [Ne.symm hj])
      · simp
  · intro a b l hab
    rw [Matrix.sum_mul]
    apply sum_eq_zero
    intro i _
    rw [Matrix.mul_sum]
    exact sum_eq_zero fun j _ => ho _ _ _ (by simp [hab])
  · intro l
    simpa only [Fintype.sum_prod_type] using sP l
  · intro a
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← eq, sum_add_distrib, ← Finset.smul_sum, dec, ← Finset.sum_smul,
      ← Finset.sum_div, tr]

-- Sampling one weighted projector and assigning the complement independently
-- yields visibility 1/3 for every POVM.
set_option maxHeartbeats 1500000 in
theorem OMA.partial_2 (N : ℕ) (hn : 1 ≤ N) (E : Fin N → M)
    (hp : ∀ a, (E a).PosSemidef) (hs : ∑ a, E a = 1) :
      ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin N → Fin L → M),
        0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
        (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
        (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
        (∀ l, ∑ a, P a l = 1) ∧
        ∀ a, ((1 / 3 : ℝ) : ℂ) • E a + ((1 - 1 / 3 : ℝ) : ℂ) • (((E a).trace / 3) • (1 : M)) =
          ∑ l, (p l : ℂ) • P a l := by
  classical
  refine OMA.partial_1 (1 / 3) ?_ N hn E hp hs
  intro I _ _ w Q hw hQ hsum
  have sw : ∑ i, (w i : ℂ) = 3 := by
    simpa [trace_sum, trace_smul, (hQ _).2.2] using congrArg Matrix.trace hsum
  have sr : ∑ i, w i = 3 := by exact_mod_cast sw
  let e := (Fintype.equivFin (I × I)).symm
  let p (x : I × I) := w x.1 * w x.2 / 9
  let P (a : I) (x : I × I) : M :=
    (if x.1 = a then Q x.1 else 0) + (if x.2 = a then 1 - Q x.1 else 0)
  refine ⟨_, fun l => p (e l), fun a l => P a (e l), Fintype.card_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    unfold p
    exact div_nonneg (mul_nonneg (hw _) (hw _)) (by norm_num)
  · rw [e.sum_comp, Fintype.sum_prod_type]
    simp only [p, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, sr]
    norm_num
  · intro a l
    have H := (hQ (e l).1).1
    have J := (hQ (e l).1).2.1
    dsimp only [P]
    split_ifs <;> simp [H, sub_mul, mul_sub, J]
  · intro a b l hab
    have J := (hQ (e l).1).2.1
    dsimp only [P]
    split_ifs <;> simp [sub_mul, mul_sub, J] <;> grind
  · intro l
    simp [P, sum_add_distrib]
  · intro a
    have S : (∑ l, (p (e l) : ℂ) • P a (e l)) = ∑ x, (p x : ℂ) • P a x :=
      e.sum_comp (fun x => (p x : ℂ) • P a x)
    rw [S, Fintype.sum_prod_type]
    simp only [P, smul_add, smul_ite, smul_zero, sum_add_distrib]
    have left : (∑ i, ∑ j, if i = a then (p (i,j) : ℂ) • Q i else 0) =
        ((w a : ℂ) * 3 / 9) • Q a := by
      rw [sum_eq_single a]
      · simp only [if_true, ← Finset.sum_smul, p, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_ofNat, ← Finset.sum_div, ← Finset.mul_sum, sw]
      · intro i _ hi
        simp [hi]
      · simp
    rw [left]
    simp only [sum_ite_eq', mem_univ, if_true]
    have right : (∑ i, (p (i,a) : ℂ) • (1 - Q i)) =
        ((w a : ℂ) / 9) • ((3 : ℂ) • (1 : M) - 1) := by
      have term (i : I) : (p (i,a) : ℂ) • (1 - Q i) =
          ((w a : ℂ) / 9) • ((w i : ℂ) • (1 - Q i)) := by
        rw [smul_smul]
        congr 1
        simp only [p, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      simp_rw [term, ← Finset.smul_sum]
      congr 1
      simp_rw [smul_sub, sum_sub_distrib, ← Finset.sum_smul, sw, hsum]
    rw [right]
    push_cast
    module
