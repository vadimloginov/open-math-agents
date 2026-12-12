import OMAStatements.S_mo_417176
import Mathlib

-- Problem: mo-417176
-- Upstream: https://mathoverflow.net/questions/417176
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_417176
open OMA.S_mo_417176 Matrix
open scoped Kronecker
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma su : IsRealLieSubalgebraSu (IsSu (ι := ι)) := by
  refine ⟨fun _ h => h, by simp [IsSu], ?_, ?_, ?_⟩
  · intro A B a b
    simp [IsSu, a.1, a.2, b.1, b.2, add_comm]
  · intro r A a
    simp [IsSu, a.1, a.2]
  · intro A B a b
    simp [IsSu, matComm, a.1, b.1, trace_mul_comm A B]

section
variable [DecidableEq ι]
lemma diagComm (A B : Matrix ι ι ℂ) (a : IsCartanSu A) (b : IsCartanSu B) :
    matComm A B = 0 := by
  have d (M : Matrix ι ι ℂ) (h : IsCartanSu M) : M = diagonal M.diag := by
    ext i j
    by_cases e : i = j
    · subst j; simp
    · simp [e, h.2 i j e]
  rw [d A a, d B b, matComm, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp [mul_comm]

lemma maximal (B : Matrix ι ι ℂ) (b : IsSu B)
    (h : ∀ A, IsCartanSu A → matComm A B = 0) : IsCartanSu B := by
  refine ⟨b, ?_⟩
  intro i j e
  let d : ι → ℂ := fun k => (if k = i then Complex.I else 0) -
    (if k = j then Complex.I else 0)
  have a : IsCartanSu (diagonal d) := by
    refine ⟨⟨?_, ?_⟩, fun k l ne => diagonal_apply_ne _ ne⟩
    · ext k l
      by_cases eq : k = l
      · subst l; simp [d]
        split_ifs <;> simp
      · simp [eq, Ne.symm eq]
    · simp [trace, d, Finset.sum_sub_distrib]
  have z := congrArg (fun M => M i j) (h _ a)
  simp [matComm, diagonal_mul, mul_diagonal, d, e, Ne.symm e] at z
  apply (mul_eq_zero.mp (show (2 * Complex.I) * B i j = 0 by
    linear_combination z)).resolve_left (by simp)

end

lemma soSu (A : Matrix ι ι ℂ) (a : IsSo A) : IsSu A := by
  have t (i j : ι) : A j i = -A i j := congrArg (fun M => M i j) a.1
  constructor
  · ext i j
    simp [t i j, Complex.ext_iff, a.2]
  · apply Finset.sum_eq_zero
    intro i _
    change A i i = 0
    linear_combination (t i i) / 2

lemma realMul (A B : Matrix ι ι ℂ) (a : IsSo A) (b : IsSo B) (i j : ι) :
    ((A * B) i j).im = 0 := by
  simp [Matrix.mul_apply, Complex.im_sum, a.2, b.2]

lemma so : IsRealLieSubalgebraSu (IsSo (ι := ι)) := by
  refine ⟨soSu, by simp [IsSo], ?_, ?_, ?_⟩
  · intro A B a b
    simp [IsSo, a.1, b.1, a.2, b.2, add_comm]
  · intro r A a
    simp [IsSo, a.1, a.2]
  · intro A B a b
    simp [IsSo, matComm, a.1, b.1, realMul A B a b, realMul B A b a]

open scoped ComplexOrder
lemma commZero (A B : Matrix ι ι ℂ) (a : IsSu A) (b : IsSu B) (r s : ℝ)
    (h : matComm A B = (r : ℂ) • A + (s : ℂ) • B) : matComm A B = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [(su.2.2.2.2 A B a b).1, neg_mul, trace_neg, neg_eq_zero]
  have x : (matComm A B * A).trace = 0 := by
    rw [matComm, sub_mul, trace_sub, trace_mul_cycle B A A, sub_self]
  have y : (matComm A B * B).trace = 0 := by
    rw [matComm, sub_mul, trace_sub, trace_mul_cycle A B B, sub_self]
  conv_lhs => arg 1; rhs; rw [h]
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul, x, y]
  simp

lemma minors (A B : Matrix (Fin 2) (Fin 2) ℂ) (a : IsSu A) (b : IsSu B)
    (h : matComm A B = 0) (i j k l : Fin 2) :
    A i j * B k l = B i j * A k l := by
  have ta := a.2
  have tb := b.2
  simp [trace, Fin.sum_univ_two] at ta tb
  have ea : A 1 1 = -A 0 0 := by linear_combination ta
  have eb : B 1 1 = -B 0 0 := by linear_combination tb
  have c (u v : Fin 2) := congrArg (fun M => M u v) h
  simp [matComm, Matrix.mul_apply, Fin.sum_univ_two] at c
  have x := c.1.2
  have y := c.2.1
  have z := c.1.1
  rw [ea, eb] at x y
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [ea, eb] <;> first | ring1 | linear_combination x / 2 | linear_combination -x / 2 |
      linear_combination y / 2 | linear_combination -y / 2 | linear_combination z |
      linear_combination -z

lemma two (A B : Matrix (Fin 2) (Fin 2) ℂ) (a : IsSu A) (b : IsSu B)
    (ind : ∀ r s : ℝ, (r : ℂ) • A + (s : ℂ) • B = 0 → r = 0 ∧ s = 0)
    (r s : ℝ) (h : matComm A B = (r : ℂ) • A + (s : ℂ) • B) : False := by
  have n : A ≠ 0 := by
    intro e
    exact one_ne_zero (ind 1 0 (by simp [e])).1
  obtain ⟨i,j,ne⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h'
    exact n (Matrix.ext fun i j => h' i j)
  let t := B i j / A i j
  have eq : B = t • A := by
    ext k l
    rw [Matrix.smul_apply, smul_eq_mul, show t = B i j / A i j from rfl, div_mul_eq_mul_div,
      eq_div_iff ne, mul_comm]
    exact minors A B a b (commZero A B a b r s h) i j k l
  have starEq := b.1
  rw [eq, conjTranspose_smul, a.1, smul_neg, neg_inj] at starEq
  have re : star t = t := mul_right_cancel₀ ne
    (congrArg (fun M => M i j) starEq : star t * A i j = t * A i j)
  have rt : (t.re : ℂ) = t := by
    refine Complex.ext ?_ ?_
    · rfl
    have := congrArg Complex.im re
    simp at this ⊢
    linarith
  exact one_ne_zero (ind (-t.re) 1 (by simp [rt, eq])).2

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
lemma leftSu (A : Matrix ι ι ℂ) (a : IsSu A) : IsSu (kronLeft (κ := κ) A) := by
  constructor
  · rw [kronLeft, conjTranspose_kronecker, a.1, conjTranspose_one]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp [kroneckerMap_apply]
  · simp [kronLeft, trace_kronecker, a.2]

omit [DecidableEq κ] in
lemma rightSu (B : Matrix κ κ ℂ) (b : IsSu B) : IsSu (kronRight (ι := ι) B) := by
  constructor
  · rw [kronRight, conjTranspose_kronecker, b.1, conjTranspose_one]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp [kroneckerMap_apply]
  · simp [kronRight, trace_kronecker, b.2]

omit [DecidableEq ι] in
lemma leftComm (A B : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (matComm A B) = matComm (kronLeft A) (kronLeft B) := by
  unfold matComm kronLeft
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [kroneckerMap_apply, sub_mul]

omit [DecidableEq κ] in
lemma rightComm (A B : Matrix κ κ ℂ) :
    kronRight (ι := ι) (matComm A B) = matComm (kronRight A) (kronRight B) := by
  unfold matComm kronRight
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [kroneckerMap_apply, mul_sub]

lemma cross (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    matComm (kronLeft A) (kronRight B) = 0 := by
  simp [matComm, kronLeft, kronRight, ← mul_kronecker_mul]

lemma combined : IsRealLieSubalgebraSu (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
    ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A ∧ IsSu B ∧ M = kronLeft A + kronRight B) := by
  obtain ⟨_,zeroS,addS,scaleS,commS⟩ := su (ι := ι)
  refine ⟨?_, ⟨0,0,zeroS,su.2.1,by simp [kronLeft,kronRight]⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨A,B,a,b,rfl⟩
    exact su.2.2.1 _ _ (leftSu A a) (rightSu B b)
  · rintro _ _ ⟨A,B,a,b,rfl⟩ ⟨C,D,c,d,rfl⟩
    refine ⟨A+C,B+D,addS _ _ a c,su.2.2.1 _ _ b d,?_⟩
    unfold kronLeft kronRight
    rw [add_kronecker, kronecker_add]
    abel
  · rintro r _ ⟨A,B,a,b,rfl⟩
    refine ⟨_,_,scaleS r _ a,su.2.2.2.1 r _ b,?_⟩
    unfold kronLeft kronRight
    rw [smul_kronecker, kronecker_smul, smul_add]
  · rintro _ _ ⟨A,B,a,b,rfl⟩ ⟨C,D,c,d,rfl⟩
    refine ⟨_,_,commS _ _ a c,su.2.2.2.2 _ _ b d,?_⟩
    rw [leftComm,rightComm]
    have x := sub_eq_zero.mp (cross A D)
    have y := sub_eq_zero.mp (cross C B)
    unfold matComm
    rw [add_mul,add_mul,mul_add,mul_add,mul_add,mul_add,x,y]
    abel

end OMA.Aux_mo_417176

open OMA.S_mo_417176 OMA.Aux_mo_417176 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_417176.main := by
  refine ⟨?_, two, ?_⟩
  · intro ι _ _
    refine ⟨su, ⟨fun _ h => h.1, by simp [IsCartanSu, IsSu], ?_, ?_, ?_⟩,
      diagComm, maximal, so⟩
    · intro A B a b
      exact ⟨su.2.2.1 _ _ a.1 b.1, fun i j e => by simp [a.2 i j e,b.2 i j e]⟩
    · intro r A a
      exact ⟨su.2.2.2.1 _ _ a.1, fun i j e => by simp [a.2 i j e]⟩
    · intro A B a b
      rw [diagComm A B a b]
      simp [IsCartanSu, IsSu]
  · intro ι κ _ _ _ _ _ _
    refine ⟨leftSu,rightSu,leftComm,rightComm,?_,?_,cross,?_,combined⟩
    · intro A C h
      obtain ⟨k⟩ := ‹Nonempty κ›
      ext i j
      simpa [kronLeft, kroneckerMap_apply] using congrArg (fun M => M (i,k) (j,k)) h
    · intro B D h
      obtain ⟨i⟩ := ‹Nonempty ι›
      ext k l
      simpa [kronRight, kroneckerMap_apply] using congrArg (fun M => M (i,k) (i,l)) h
    · intro A B a b h
      have z : A = 0 := by
        ext i j
        have t := congrArg (fun M => ∑ k : κ, M (i,k) (j,k)) h
        have tb := b.2
        simp [trace] at tb
        change (∑ k : κ, A i j * (1 : Matrix κ κ ℂ) k k) =
          ∑ k : κ, (1 : Matrix ι ι ℂ) i j * B k k at t
        rw [← Finset.mul_sum, ← Finset.mul_sum, tb, mul_zero] at t
        simpa [nsmul_eq_mul, Fintype.card_ne_zero] using t
      refine ⟨z, ?_⟩
      obtain ⟨i⟩ := ‹Nonempty ι›
      ext k l
      simpa [kronLeft,kronRight,z,kroneckerMap_apply] using
        congrArg (fun M => M (i,k) (i,l)) h.symm
