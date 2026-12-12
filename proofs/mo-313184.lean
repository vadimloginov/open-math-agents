import OMAStatements.S_mo_313184
import Mathlib

-- Problem: mo-313184
-- Upstream: https://mathoverflow.net/questions/313184
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_313184
namespace OMA.Aux_mo_313184

abbrev Mat (m n : ℕ) := Fin m → Fin n → ℚ
variable {a b c d : ℕ}

lemma assoc (A : Mat a b) (B : Mat b c) (C : Mat c d) :
    matMul a c d (matMul a b c A B) C = matMul a b d A (matMul b c d B C) := by
  funext i j
  simp only [matMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma carry (A : Mat a b) (B : Mat c d) (X : Mat a a) (Y : Mat d d)
    (U : Mat b b) (V : Mat c c) (C D : Mat b c)
    (h : matMul a a b X A = matMul a b b A U)
    (k : matMul c d d B Y = matMul c c d V B)
    (e : matMul b b c U C + matMul b c c D V = 0) :
    matMul a a d X (matMul a b d A (matMul b c d C B)) +
    matMul a d d (matMul a b d A (matMul b c d D B)) Y = 0 := by
  have eq := congrArg (fun Z => matMul a b d A (matMul b c d Z B)) e
  have aux (P Q : Mat b c) :
      matMul a b d A (matMul b c d (P + Q) B) =
      matMul a b d A (matMul b c d P B) + matMul a b d A (matMul b c d Q B) := by
    funext i j
    simp [matMul, add_mul, mul_add, Finset.sum_add_distrib]
  simp only [aux, assoc] at eq
  rw [← assoc, h, assoc, assoc, assoc, k]
  convert eq using 1
  funext i j
  simp [matMul]

lemma restrictSplit {t : ℕ} (A B : Mat t 3) (P Q : Mat 3 t)
    (X : Mat t t) (U V C : Mat 3 3) (S : Mat t t)
    (p : matMul 3 t 3 P A = fun i j => if i = j then 1 else 0)
    (q : matMul 3 t 3 Q B = fun i j => if i = j then 1 else 0)
    (h : matMul 3 t t P X = matMul 3 3 t U P)
    (k : matMul t t 3 X B = matMul t 3 3 B V)
    (e : matMul t 3 t A (matMul 3 3 t C Q) =
      matMul t t t S X - matMul t t t X S) :
    C = matMul 3 3 3 (matMul 3 t 3 P (matMul t t 3 S B)) V -
      matMul 3 3 3 U (matMul 3 t 3 P (matMul t t 3 S B)) := by
  have eq := congrArg (fun Z => matMul 3 t 3 P (matMul t t 3 Z B)) e
  have aux (M N : Mat t t) :
      matMul 3 t 3 P (matMul t t 3 (M - N) B) =
      matMul 3 t 3 P (matMul t t 3 M B) - matMul 3 t 3 P (matMul t t 3 N B) := by
    funext i j
    simp [matMul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [aux, assoc, q, k] at eq
  rw [← assoc P A, p, ← assoc P X, h] at eq
  simp only [assoc] at eq ⊢
  convert eq using 1
  funext i j
  simp [matMul]

lemma eqX_A (i j : Fin 3) : X_A i j = if i.val = 1 ∧ j.val = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma eqY_A (i j : Fin 3) : Y_A i j = if i.val = 2 ∧ j.val = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma eqX_I (i j : Fin 3) : X_I i j = if i.val = 0 ∧ j.val = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma eqY_I (i j : Fin 3) : Y_I i j = if i.val = 0 ∧ j.val = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma obstruction : ¬ Ext1Zero 3 3 X_I Y_I X_A Y_A := by
  intro h
  let C : Mat 3 3 := fun i j => if i.val = 2 ∧ j.val = 2 then 1 else 0
  obtain ⟨S, hx, _⟩ := h C 0 (by
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [matMul, Fin.sum_univ_three, C, eqX_A, eqX_I]
    decide)
    (by
      funext i j
      fin_cases i <;> fin_cases j <;> norm_num [matMul, Fin.sum_univ_three, C, eqY_I])
    (by
      funext i j
      fin_cases i <;> fin_cases j <;> norm_num [matMul, Fin.sum_univ_three, C, eqY_A]
      decide)
    (by funext i j; simp [matMul])
  have := congrFun (congrFun hx 2) 2
  simp only [matMul, Fin.sum_univ_three, Pi.sub_apply] at this
  change (1 : ℚ) = S 2 0 * 0 + S 2 1 * 0 + S 2 2 * 0 -
    (0 * S 0 2 + 0 * S 1 2 + 0 * S 2 2) at this
  norm_num at this

end OMA.Aux_mo_313184
open OMA.Aux_mo_313184

theorem OMA.solution : type_of% @OMA.S_mo_313184.main := by
  refine ⟨?_, ?_, ?_, ?_, obstruction, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
        norm_num [algMul, algOne] <;> first | ring1 | (change a 2 + 0 * a 0 = a 2; ring)
    · intro a ha
      refine ⟨![(a 0)⁻¹, -a 1 / a 0 ^ 2, -a 2 / a 0 ^ 2], ?_⟩
      funext i
      fin_cases i
      · change a 0 * (a 0)⁻¹ = 1
        exact mul_inv_cancel₀ ha
      · change a 0 * (-a 1 / a 0 ^ 2) + a 1 * (a 0)⁻¹ = 0
        field_simp
        ring
      · change a 0 * (-a 2 / a 0 ^ 2) + a 2 * (a 0)⁻¹ = 0
        field_simp
        ring
    · intro a b ha hb
      funext i
      fin_cases i <;> norm_num [algMul, ha, hb]
    · unfold isRadSqZeroMod
      refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;> norm_num [matMul, Fin.sum_univ_three, eqX_A, eqY_A] <;> decide
    · unfold isRadSqZeroMod
      refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;> norm_num [matMul, Fin.sum_univ_three, eqX_I, eqY_I]
  · intro F G h g
    have e (i j : Fin 3) := congrFun (congrFun g i) j
    have x (i : Fin 3) := congrFun (congrFun h.1 i) 0
    have y (i : Fin 3) := congrFun (congrFun h.2 i) 0
    have x0 := x 0
    have x1 := x 1
    have x2 := x 2
    have y0 := y 0
    have y1 := y 1
    have y2 := y 2
    have p := e 1 1
    have q := e 1 2
    have r := e 2 2
    simp only [matMul, Fin.sum_univ_three] at x0 x1 x2 y0 y1 y2 p q r
    norm_num [eqX_A, eqX_I, eqY_A, eqY_I, Fin.ext_iff] at x0 x1 x2 y0 y1 y2 p q r
    rw [x1, x2] at p
    rw [y1, y2] at q r
    simp at p q r
    grind
  · intro n X Y _ C D hxx hxy hyx hyy
    refine ⟨fun i j => if j.val = 0 then 0 else if j.val = 1 then C i 0 else D i 0, ?_, ?_⟩ <;>
      funext i j <;>
      have xx := congrFun (congrFun hxx i) 0 <;>
      have xy := congrFun (congrFun hxy i) 0 <;>
      have yx := congrFun (congrFun hyx i) 0 <;>
      have yy := congrFun (congrFun hyy i) 0 <;>
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    all_goals
      rcases hj with rfl | rfl | rfl <;>
        norm_num [matMul, Fin.sum_univ_three, eqX_A, eqY_A] at xx xy yx yy ⊢ <;>
        (try simp +decide) <;> linarith
  · intro m X Y _ C D hxx hxy hyx hyy
    refine ⟨fun i j => if i.val = 0 then 0 else if i.val = 1 then -C 0 j else -D 0 j, ?_, ?_⟩ <;>
      funext i j <;>
      have xx := congrFun (congrFun hxx 0) j <;>
      have xy := congrFun (congrFun hxy 0) j <;>
      have yx := congrFun (congrFun hyx 0) j <;>
      have yy := congrFun (congrFun hyy 0) j <;>
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    all_goals
      rcases hi with rfl | rfl | rfl <;>
        norm_num [matMul, Fin.sum_univ_three, eqX_I, eqY_I, Finset.sum_neg_distrib] at xx xy yx yy ⊢ <;>
        (try simp +decide) <;> linarith
  · rintro t X Y ⟨A, P, ha, hp, p⟩ ⟨B, Q, hb, hq, q⟩ h
    apply obstruction
    intro C D xx xy yx yy
    obtain ⟨S, sx, sy⟩ := h _ _
      (carry A Q X X X_A X_I C C ha.1.symm hq.1 xx)
      (carry A Q X Y X_A Y_I D C ha.1.symm hq.2 xy)
      (carry A Q Y X Y_A X_I C D ha.2.symm hq.1 yx)
      (carry A Q Y Y Y_A Y_I D D ha.2.symm hq.2 yy)
    exact ⟨_, restrictSplit A B P Q X X_A X_I C S p q hp.1 hb.1.symm sx,
      restrictSplit A B P Q Y Y_A Y_I D S p q hp.2 hb.2.symm sy⟩
