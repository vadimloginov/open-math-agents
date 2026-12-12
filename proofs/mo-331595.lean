import OMAStatements.S_mo_331595
import Mathlib

-- Problem: mo-331595
-- Upstream: https://mathoverflow.net/questions/331595
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_331595 Finset
namespace OMA.Aux_mo_331595

variable {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)

lemma degree (k : ℕ) (U : Finset (Fin (2 * m))) (h : U.card ≠ 2 * k) :
    grassmannPow (quadForm A) k U = 0 := by
  induction k generalizing U with
  | zero => simp [grassmannPow, grassmannOne, show U ≠ ∅ by intro e; simp [e] at h]
  | succ k ih =>
    rw [grassmannPow, wedge]
    refine sum_eq_zero fun S _ => sum_eq_zero fun T _ => ?_
    split
    · next p =>
        obtain ⟨d,rfl⟩ := p
        rw [card_union_of_disjoint d] at h
        by_cases ht : T.card = 2 * k
        · have hs : quadForm A S = 0 := by
            refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
            split
            · next q =>
                obtain ⟨lt,rfl⟩ := q
                simp [lt.ne] at h
                omega
            · rfl
          rw [hs, mul_zero, zero_mul]
        · rw [ih T ht, mul_zero]
    · rfl

lemma top :
    berezin (grassmannExp (quadForm A)) =
      (1 / (Nat.factorial m : ℝ)) * berezin (grassmannPow (quadForm A) m) := by
  unfold berezin grassmannExp
  refine sum_eq_single_of_mem m (by simp) fun k _ hk => ?_
  rw [degree A k univ (by simp [Ne.symm hk]), mul_zero]

lemma first : grassmannPow (quadForm A) 1 = quadForm A := by
  funext U
  rw [grassmannPow, grassmannPow, wedge]
  trans ∑ S, if S = U then quadForm A S else 0
  · refine sum_congr rfl fun S _ => ?_
    rw [sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp [grassmannOne, signST]
    · intro T _ ht
      simp [grassmannOne, ht]
  · simp

lemma pairSum (f : Finset (Fin (2 * m)) → ℝ) :
    ∑ S, f S * quadForm A S =
    ∑ i, ∑ j, if i < j then f {i,j} * A i j else 0 := by
  simp only [quadForm, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h, mul_ite]

lemma second : berezin (grassmannPow (quadForm A) 2) =
    ∑ i, ∑ j, if i < j then signST {i,j} ({i,j}ᶜ) * quadForm A ({i,j}ᶜ) * A i j else 0 := by
  rw [grassmannPow, first, berezin, wedge, ← pairSum A (fun S => signST S Sᶜ * quadForm A Sᶜ)]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_eq_single_of_mem Sᶜ (mem_univ _) ]
  · simp [disjoint_compl_right, mul_right_comm]
  · intro T _ ht
    rw [if_neg]
    intro p
    apply ht
    ext x
    have hx := mem_union.mp (show x ∈ S ∪ T by rw [p.2]; simp)
    rw [mem_compl]
    exact ⟨fun a b => disjoint_left.mp p.1 b a, hx.resolve_left⟩

lemma four (B : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) :
    berezin (grassmannExp (quadForm B)) =
      B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2 := by
  rw [top, second]
  change (1 / (Nat.factorial 2 : ℝ)) * (∑ i : Fin 4, ∑ j : Fin 4, if i < j then signST {i,j} ({i,j}ᶜ) * quadForm B ({i,j}ᶜ) * B i j else 0) = _
  simp +decide only [Fin.sum_univ_four, ite_true, ite_false, zero_add, add_zero]
  have expand (f : Fin (2 * 2) → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 :=
    Fin.sum_univ_four f
  simp +decide only [quadForm, expand, ite_true, ite_false, zero_add, add_zero]
  have c01 : (({0,1} ×ˢ ({0,1}ᶜ : Finset (Fin 4)) : Finset (Fin 4 × Fin 4)).filter (fun p => p.2 < p.1)).card = 0 := by decide
  have c02 : (({0,2} ×ˢ ({0,2}ᶜ : Finset (Fin 4)) : Finset (Fin 4 × Fin 4)).filter (fun p => p.2 < p.1)).card = 1 := by decide
  have c03 : (({0,3} ×ˢ ({0,3}ᶜ : Finset (Fin 4)) : Finset (Fin 4 × Fin 4)).filter (fun p => p.2 < p.1)).card = 2 := by decide
  have c12 : (({1,2} ×ˢ ({1,2}ᶜ : Finset (Fin 4)) : Finset (Fin 4 × Fin 4)).filter (fun p => p.2 < p.1)).card = 2 := by decide
  have c13 : (({1,3} ×ˢ ({1,3}ᶜ : Finset (Fin 4)) : Finset (Fin 4 × Fin 4)).filter (fun p => p.2 < p.1)).card = 3 := by decide
  have c23 : (({2,3} ×ˢ ({2,3}ᶜ : Finset (Fin 4)) : Finset (Fin 4 × Fin 4)).filter (fun p => p.2 < p.1)).card = 4 := by decide
  simp only [signST, c01, c02, c03, c12, c13, c23]
  norm_num [Nat.factorial]
  ring

lemma detFour (B : Matrix (Fin 4) (Fin 4) ℝ) (h : B.transpose = -B) :
    (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)^2 = B.det := by
  have skew (i j : Fin 4) : B j i = - B i j := congrArg (fun M => M i j) h
  have diag (i : Fin 4) : B i i = 0 := by linarith [skew i i]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp only [show (0 : Fin 3).succ = 1 by rfl,
    show (0 : Fin 4).succAbove 0 = 1 by rfl,
    show (1 : Fin 4).succAbove 0 = 0 by rfl,
    show (2 : Fin 4).succAbove 0 = 0 by rfl,
    show (3 : Fin 4).succAbove 0 = 0 by rfl,
    show (1 : Fin 3).succ = 2 by rfl,
    show (0 : Fin 4).succAbove 1 = 2 by rfl,
    show (1 : Fin 4).succAbove 1 = 2 by rfl,
    show (2 : Fin 4).succAbove 1 = 1 by rfl,
    show (3 : Fin 4).succAbove 1 = 1 by rfl,
    show (2 : Fin 3).succ = 3 by rfl,
    show (0 : Fin 4).succAbove 2 = 3 by rfl,
    show (1 : Fin 4).succAbove 2 = 3 by rfl,
    show (2 : Fin 4).succAbove 2 = 3 by rfl,
    show (3 : Fin 4).succAbove 2 = 2 by rfl]
  norm_num
  rw [diag 0, diag 1, diag 2, diag 3, skew 0 1, skew 0 2, skew 0 3,
    skew 1 2, skew 1 3, skew 2 3]
  ring

end OMA.Aux_mo_331595

open OMA.Aux_mo_331595

theorem OMA.solution : type_of% @OMA.S_mo_331595.main := by
  refine ⟨?_, fun _ A => top A, ?_, ?_, ?_⟩
  · intro m A
    funext U
    exact degree A _ U (by have := card_le_univ U; simp at this; omega)
  · intro n i f
    simp [berezin, oddDeriv]
  · intro A h
    have e : berezin (grassmannExp (quadForm A)) = A 0 1 := by
      have expand (f : Fin (2 * 1) → ℝ) : ∑ i, f i = f 0 + f 1 :=
        Fin.sum_univ_two f
      rw [top, first]
      simp +decide [berezin, quadForm, expand]
    refine ⟨e, ?_⟩
    rw [e, Matrix.det_fin_two]
    have skew (i j : Fin (2 * 1)) : A j i = - A i j := congrArg (fun M => M i j) h
    have z : A 0 0 = 0 := by linarith [skew 0 0]
    rw [z, skew 0 1]
    ring
  · intro A h
    refine ⟨four A, ?_⟩
    rw [four]
    exact detFour A h
