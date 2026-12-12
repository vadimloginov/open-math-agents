import OMAStatements.S_mo_361507
import Mathlib

-- Problem: mo-361507
-- Upstream: https://mathoverflow.net/questions/361507
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_361507
open OMA.S_mo_361507 Matrix

variable {n : ℕ}

lemma recDet (A : Matrix (Fin (n+2)) (Fin (n+2)) ℤ)
    (a : A 0 0 = 2) (b : A 0 (Fin.succ 0) = -1) (c : A (Fin.succ 0) 0 = -1)
    (r : ∀ i : Fin n, A 0 i.succ.succ = 0)
    (s : ∀ i : Fin n, A i.succ.succ 0 = 0) :
    A.det = 2 * (A.submatrix Fin.succ Fin.succ).det -
      (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [r, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, a, b,
    Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
  rw [det_succ_column_zero (A.submatrix Fin.succ (Fin.succ 0).succAbove), Fin.sum_univ_succ]
  have cc : A 1 0 = -1 := c
  simp [submatrix_apply, cc, s, submatrix_submatrix,
    Function.comp_def, sub_eq_add_neg]

lemma connected (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → A i j ≠ 0) :
    IsIndecomposable A := by
  rintro S ⟨i, hi⟩ ⟨j, hj⟩
  by_contra! bad
  have step (x y : Fin n) (e : x.val + 1 = y.val) : S x ↔ S y := by
    constructor
    · exact fun hx => Classical.byContradiction fun hy => h x y (.inl e) (bad x y hx hy)
    · exact fun hy => Classical.byContradiction fun hx => h y x (.inr e) (bad y x hy hx)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have allS (k : ℕ) (hk : k < n) : S ⟨k,hk⟩ ↔ S ⟨0,hn⟩ := by
    induction k with
    | zero => rfl
    | succ k ih => exact (step ⟨k,by omega⟩ ⟨k+1,hk⟩ rfl).symm.trans (ih (by omega))
  exact hj ((allS j j.isLt).mpr ((allS i i.isLt).mp hi))

lemma shiftQ (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (d x : Fin (n+1) → ℤ)
    (h : x 0 = 0) :
    cartanForm d A x = cartanForm (d ∘ Fin.succ) (A.submatrix Fin.succ Fin.succ)
      (x ∘ Fin.succ) := by
  simp [cartanForm, Fin.sum_univ_succ, h]


lemma tailF : (cartanF (n+1)).submatrix Fin.succ Fin.succ = cartanF n := by
  ext i j
  simp [cartanF, Nat.add_right_comm _ 1]

lemma weightF : symF (n+1) ∘ Fin.succ = symF n := by
  funext i
  simp [symF, Nat.add_right_comm _ 1]

lemma detF (m : ℕ) : (cartanF (m+3)).det = 2 - (m : ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [det_fin_three]; norm_num [cartanF]
  | one =>
    have eq := recDet (cartanF 4) rfl rfl rfl (by intro i; simp [cartanF]) (by intro i; simp [cartanF])
    rw [← submatrix_submatrix, tailF, tailF] at eq
    rw [eq, det_fin_three, det_fin_two]
    norm_num [cartanF]
  | more m ih jh =>
    have eq := recDet (cartanF (m+3+2)) rfl rfl rfl
      (by intro i; simp [cartanF])
      (by intro i; simp [cartanF])
    rw [← submatrix_submatrix, tailF, tailF] at eq
    rw [show m+2+3 = m+3+2 by omega, eq, ← Nat.add_right_comm m 1 3, jh, ih]
    push_cast
    ring

lemma symmF : IsSymmetrizer (cartanF n) (symF n) := by
  constructor
  · intro i
    unfold symF
    split <;> omega
  · intro i j
    unfold cartanF symF
    split_ifs <;> omega

lemma graphF : IsGeneralizedCartanMatrix (cartanF n) ∧ IsIndecomposable (cartanF n) := by
  refine ⟨⟨fun i => by simp [cartanF], ?_, ?_⟩, connected _ ?_⟩
  · intro i j hij
    unfold cartanF
    split_ifs <;> omega
  · intro i j
    constructor <;> intro hz <;> unfold cartanF at * <;> split_ifs at * <;> omega
  · intro i j h
    unfold cartanF
    split_ifs <;> omega


lemma tailG : (cartanG (n+1)).submatrix Fin.succ Fin.succ = cartanG n := by
  ext i j
  simp [cartanG]

lemma weightG : symG (n+1) ∘ Fin.succ = symG n := by
  funext i
  simp [symG]

lemma detG (m : ℕ) : (cartanG (m+1)).det = 2 - (m : ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero => change (cartanG 1).det = _; rw [det_unique]; norm_num [cartanG]
  | one => rw [det_fin_two]; norm_num [cartanG]
  | more m ih jh =>
    have eq := recDet (cartanG (m+1+2)) rfl rfl rfl
      (by intro i; simp [cartanG])
      (by intro i; simp [cartanG])
    rw [← submatrix_submatrix, tailG, tailG] at eq
    rw [show m+2+1 = m+1+2 by omega, eq, ← Nat.add_right_comm m 1 1, jh, ih]
    push_cast
    ring

lemma symmG : IsSymmetrizer (cartanG n) (symG n) := by
  constructor
  · intro i
    unfold symG
    split <;> omega
  · intro i j
    unfold cartanG symG
    split_ifs <;> omega

lemma graphG : IsGeneralizedCartanMatrix (cartanG n) ∧ IsIndecomposable (cartanG n) := by
  refine ⟨⟨fun i => by simp [cartanG], ?_, ?_⟩, connected _ ?_⟩
  · intro i j hij
    unfold cartanG
    split_ifs <;> omega
  · intro i j
    constructor <;> intro hz <;> unfold cartanG at * <;> split_ifs at * <;> omega
  · intro i j h
    unfold cartanG
    split_ifs <;> omega


lemma classify (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (k : ℕ)
    (hn : 0 < n) (hk : k ≤ n)
    (f : n = k → IsFiniteType A d)
    (a : n = k+1 → IsAffineType A d)
    (b : k+2 ≤ n → IsIndefiniteType A d) :
    (IsFiniteType A d ↔ n = k) ∧ (IsAffineType A d ↔ n = k+1) ∧
    (IsIndefiniteType A d ↔ k+2 ≤ n) := by
  have fa (hf : IsFiniteType A d) (ha : IsAffineType A d) : False := by
    obtain ⟨u,hu,he⟩ := ha.2.2
    have pos := hf.2 u ⟨⟨0,hn⟩,(hu _).ne'⟩
    have z : cartanForm d A u = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      calc
        _ = d i * u i * (∑ j, A i j * u j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros
          ring
        _ = 0 := by rw [he, mul_zero]
    omega
  have fb (hf : IsFiniteType A d) (hb : IsIndefiniteType A d) : False := by
    obtain ⟨x,hx⟩ := hb.2
    by_cases h : ∃ i, x i ≠ 0
    · exact (hf.2 x h).asymm hx
    push Not at h
    simp [cartanForm,h] at hx
  have ab (ha : IsAffineType A d) (hb : IsIndefiniteType A d) : False := by
    obtain ⟨x,hx⟩ := hb.2
    exact (ha.2.1 x).not_gt hx
  refine ⟨⟨fun h => ?_, f⟩, ⟨fun h => ?_, a⟩, ⟨fun h => ?_, b⟩⟩
  · have ha : n ≠ k+1 := fun e => fa h (a e)
    have hb : ¬ k+2 ≤ n := fun e => fb h (b e)
    omega
  · have hf : n ≠ k := fun e => fa (f e) h
    have hb : ¬ k+2 ≤ n := fun e => ab h (b e)
    omega
  · have hf : n ≠ k := fun e => fb (f e) h
    have ha : n ≠ k+1 := fun e => ab (a e) h
    omega

lemma squaresF4 (x : Fin 4 → ℤ) :
    6 * cartanForm (symF 4) (cartanF 4) x =
      6 * (2 * 0 - 1 * x 0)^2 + 2 * (3 * x 0 - 2 * x 1)^2 + 1 * (4 * x 1 - 3 * x 2)^2 + 3 * (x 2 - 2 * x 3)^2 := by
  norm_num [cartanForm, cartanF, symF, Fin.sum_univ_succ]
  ring!

lemma finiteF : IsFiniteType (cartanF 4) (symF 4) := by
  refine ⟨symmF, ?_⟩
  rintro x ⟨i,hi⟩
  by_contra! h
  have eq := squaresF4 x
  have p0 := sq_nonneg (2 * 0 - 1 * x 0)
  have p1 := sq_nonneg (3 * x 0 - 2 * x 1)
  have p2 := sq_nonneg (4 * x 1 - 3 * x 2)
  have p3 := sq_nonneg (x 2 - 2 * x 3)
  have z0 : (2 * 0 - 1 * x 0) = 0 := sq_eq_zero_iff.mp (by omega)
  have z1 : (3 * x 0 - 2 * x 1) = 0 := sq_eq_zero_iff.mp (by omega)
  have z2 : (4 * x 1 - 3 * x 2) = 0 := sq_eq_zero_iff.mp (by omega)
  have z3 : (x 2 - 2 * x 3) = 0 := sq_eq_zero_iff.mp (by omega)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at hi <;> omega

lemma squaresF5 (x : Fin 5 → ℤ) :
    6 * cartanForm (symF 5) (cartanF 5) x =
      6 * (2 * x 0 - 1 * x 1)^2 + 2 * (3 * x 1 - 2 * x 2)^2 + 1 * (4 * x 2 - 3 * x 3)^2 + 3 * (x 3 - 2 * x 4)^2 := by
  norm_num [cartanForm, cartanF, symF, Fin.sum_univ_succ]
  ring!

lemma affineF : IsAffineType (cartanF 5) (symF 5) := by
  refine ⟨symmF, ?_, ![1, 2, 3, 4, 2], ?_, ?_⟩
  · intro x
    have eq := squaresF5 x
    have p0 := sq_nonneg (2 * x 0 - 1 * x 1)
    have p1 := sq_nonneg (3 * x 1 - 2 * x 2)
    have p2 := sq_nonneg (4 * x 2 - 3 * x 3)
    have p3 := sq_nonneg (x 3 - 2 * x 4)
    omega
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> norm_num [cartanF, Fin.sum_univ_succ]

lemma negF (hn : 6 ≤ n) : IsIndefiniteType (cartanF n) (symF n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨symmF, ![1, 2, 4, 6, 8, 4], ?_⟩
    norm_num [cartanForm, cartanF, symF, Fin.sum_univ_succ]
  | succ n _ ih =>
    obtain ⟨x,hx⟩ := ih.2
    refine ⟨symmF, Fin.cons 0 x, ?_⟩
    rw [shiftQ _ _ _ (by simp), weightF, tailF]
    simpa [Function.comp_def] using hx


lemma squaresG2 (x : Fin 2 → ℤ) :
    2 * cartanForm (symG 2) (cartanG 2) x =
      3 * (2 * 0 - 1 * x 0)^2 + 1 * (3 * x 0 - 2 * x 1)^2 := by
  norm_num [cartanForm, cartanG, symG, Fin.sum_univ_succ]
  ring!

lemma finiteG : IsFiniteType (cartanG 2) (symG 2) := by
  refine ⟨symmG, ?_⟩
  rintro x ⟨i,hi⟩
  by_contra! h
  have eq := squaresG2 x
  have p0 := sq_nonneg (2 * 0 - 1 * x 0)
  have p1 := sq_nonneg (3 * x 0 - 2 * x 1)
  have z0 : (2 * 0 - 1 * x 0) = 0 := sq_eq_zero_iff.mp (by omega)
  have z1 : (3 * x 0 - 2 * x 1) = 0 := sq_eq_zero_iff.mp (by omega)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at hi <;> omega

lemma squaresG3 (x : Fin 3 → ℤ) :
    2 * cartanForm (symG 3) (cartanG 3) x =
      3 * (2 * x 0 - 1 * x 1)^2 + 1 * (3 * x 1 - 2 * x 2)^2 := by
  norm_num [cartanForm, cartanG, symG, Fin.sum_univ_succ]
  ring!

lemma affineG : IsAffineType (cartanG 3) (symG 3) := by
  refine ⟨symmG, ?_, ![1, 2, 3], ?_, ?_⟩
  · intro x
    have eq := squaresG3 x
    have p0 := sq_nonneg (2 * x 0 - 1 * x 1)
    have p1 := sq_nonneg (3 * x 1 - 2 * x 2)
    omega
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> norm_num [cartanG, Fin.sum_univ_succ]

lemma negG (hn : 4 ≤ n) : IsIndefiniteType (cartanG n) (symG n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨symmG, ![1, 2, 4, 6], ?_⟩
    norm_num [cartanForm, cartanG, symG, Fin.sum_univ_succ]
  | succ n _ ih =>
    obtain ⟨x,hx⟩ := ih.2
    refine ⟨symmG, Fin.cons 0 x, ?_⟩
    rw [shiftQ _ _ _ (by simp), weightG, tailG]
    simpa [Function.comp_def] using hx


lemma isolate {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)
    (hk : 0 < k)
    (cert : ∀ t : Fin k, ∃ v : Fin k → ℤ, (∀ a, 0 ≤ v a) ∧ 2 ≤ v t ∧
      ∀ a, ∑ b, B a b * v b = if a = t then 1 else 0)
    (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (e : Fin k → Fin n)
    (hn : k < n) (g : IsGeneralizedCartanMatrix A) (c : IsIndecomposable A)
    (sub : ∀ a b, A (e a) (e b) = B a b) : ¬ IsFiniteType A d := by
  intro hf
  have outside : ∃ j, j ∉ Set.range e := by
    by_contra! h
    have hh := Fintype.card_le_of_surjective e h
    simp at hh
    omega
  obtain ⟨_,j,⟨t,rfl⟩,hj,edge⟩ := c (Set.range e) ⟨_,⟨⟨0,hk⟩,rfl⟩⟩ outside
  have ne (a) : e a ≠ j := fun he => hj ⟨a,he⟩
  obtain ⟨v,hv,ht,hB⟩ := cert t
  let x (i : Fin n) : ℤ := (if j = i then 1 else 0) + ∑ b, if e b = i then v b else 0
  have xp (i) : 0 ≤ x i := by
    apply add_nonneg
    · split <;> decide
    · apply Finset.sum_nonneg
      intro b _
      split
      · exact hv b
      · exact le_rfl
  have xj : x j = 1 := by simp [x, ne]
  have row (i) : ∑ l, A i l * x l = A i j + ∑ b, A i (e b) * v b := by
    simp only [x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l b =>
      A i l * (if e b = l then v b else 0))]
    simp [mul_ite]
  have bound (i) : ∑ l, A i l * x l ≤ 0 := by
    rw [row]
    by_cases h : i ∈ Set.range e
    · obtain ⟨a,rfl⟩ := h
      simp only [sub,hB]
      have := g.2.1 _ _ (ne a)
      split
      · subst a
        omega
      · omega
    have nonpos (b) : A i (e b) ≤ 0 :=
      g.2.1 _ _ (fun eq => h ⟨b,eq.symm⟩)
    by_cases he : i = j
    · subst i
      have rev : A j (e t) ≠ 0 := fun h0 => edge ((g.2.2 _ _).mpr h0)
      have ht' : A j (e t) ≤ -1 := by have := nonpos t; omega
      rw [g.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
      have rest : (∑ b ∈ Finset.univ.erase t, A j (e b) * v b) ≤ 0 :=
        Finset.sum_nonpos fun b _ => mul_nonpos_of_nonpos_of_nonneg (nonpos b) (hv b)
      have := mul_le_mul_of_nonneg_right ht' (hv t)
      linarith
    · exact add_nonpos (g.2.1 _ _ he) (Finset.sum_nonpos fun b _ =>
        mul_nonpos_of_nonpos_of_nonneg (nonpos b) (hv b))
  apply (hf.2 x ⟨j,by omega⟩).not_ge
  apply Finset.sum_nonpos
  intro i _
  calc
    _ = d i * x i * (∑ l, A i l * x l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hf.1.1 i).le (xp i)) (bound i)

lemma certF (t : Fin 4) : ∃ v : Fin 4 → ℤ, (∀ a, 0 ≤ v a) ∧ 2 ≤ v t ∧
    ∀ a, ∑ b, cartanF 4 a b * v b = if a = t then 1 else 0 := by
  refine ⟨![![2,3,4,2], ![3,6,8,4], ![2,4,6,3], ![1,2,3,2]] t, ?_, ?_, ?_⟩
  · intro a
    fin_cases t <;> fin_cases a <;> decide
  · fin_cases t <;> decide
  · intro a
    fin_cases t <;> fin_cases a <;> norm_num [Fin.sum_univ_succ, cartanF]

lemma certG (t : Fin 2) : ∃ v : Fin 2 → ℤ, (∀ a, 0 ≤ v a) ∧ 2 ≤ v t ∧
    ∀ a, ∑ b, cartanG 2 a b * v b = if a = t then 1 else 0 := by
  refine ⟨![![2,3], ![1,2]] t, ?_, ?_, ?_⟩
  · intro a
    fin_cases t <;> fin_cases a <;> decide
  · fin_cases t <;> decide
  · intro a
    fin_cases t <;> fin_cases a <;> norm_num [Fin.sum_univ_succ, cartanG]

end OMA.Aux_mo_361507

open OMA.Aux_mo_361507 OMA.S_mo_361507

theorem OMA.solution : type_of% @OMA.S_mo_361507.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨graphF.1, graphF.2, ?_, classify _ _ 4 (by omega) hn ?_ ?_ negF⟩
    · have h := detF (n-3)
      rw [Nat.sub_add_cancel (by omega)] at h
      omega
    · rintro rfl
      exact finiteF
    · rintro rfl
      exact affineF
  · intro n hn
    refine ⟨graphG.1, graphG.2, ?_, classify _ _ 2 (by omega) hn ?_ ?_ negG⟩
    · have h := detG (n-1)
      rw [Nat.sub_add_cancel (by omega)] at h
      omega
    · rintro rfl
      exact finiteG
    · rintro rfl
      exact affineG
  · intro n A d e hn g c _ sub
    exact isolate _ (by decide) certF A d e hn g c sub
  · intro n A d e hn g c _ sub
    exact isolate _ (by decide) certG A d e hn g c sub
