import OMAStatements.S_mo_471756
import Mathlib

-- Problem: mo-471756
-- Upstream: https://mathoverflow.net/questions/471756
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_471756

abbrev M (F : Type) := Matrix (Fin 2) (Fin 2) F
abbrev V (F : Type) := Fin 3 → F

variable {F : Type} [Field F]

def coords : M F ≃ F × V F where
  toFun A := (A 1 1, ![A 0 1, A 1 0, A 0 0 - A 1 1])
  invFun p := !![p.2 2 + p.1, p.2 0; p.2 1, p.1]
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  right_inv p := by
    apply Prod.ext
    · rfl
    funext i
    fin_cases i <;> simp

def rel (x y : V F) := ∀ i j, x i * y j = x j * y i

lemma comm (A B : M F) :
    A * B = B * A ↔ rel (coords A).2 (coords B).2 := by
  constructor
  · intro h
    have e (i j : Fin 2) := congrArg (fun C : M F => C i j) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    intro i j
    fin_cases i <;> fin_cases j <;> simp [coords] <;>
      first | linear_combination e 0 0 | linear_combination -e 0 0 | linear_combination e 0 1 | linear_combination -e 0 1 | linear_combination e 1 0 | linear_combination -e 1 0
  · intro h
    have a := h 0 1
    have b := h 0 2
    have c := h 1 2
    simp [coords] at a b c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals first | linear_combination a | linear_combination -a |
      linear_combination -b | linear_combination c

lemma fiber [Fintype F] [DecidableEq (V F)] (x : V F)
    [Fintype {y // rel x y}] :
    Fintype.card {y // rel x y} + (if x = 0 then Fintype.card F else 0) =
      Fintype.card F + (if x = 0 then Fintype.card F ^ 3 else 0) := by
  by_cases hx : x = 0
  · subst x
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv
      (p := rel (0 : V F)) (by simp [rel]))]
    simp [V, add_comm]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  let e : F ≃ {y // rel x y} :=
    { toFun := fun t => ⟨fun j => x j * t, by intro j k; dsimp; ring⟩
      invFun := fun y => y.val i / x i
      left_inv := by intro t; exact mul_div_cancel_left₀ t hi
      right_inv := by
        intro y
        apply Subtype.ext
        funext j
        change x j * (y.val i / x i) = y.val j
        rw [← mul_div_assoc, y.property j i, mul_div_cancel_left₀ _ hi] }
  simp [hx, Fintype.card_congr e.symm]

def splitPairs :
    {p : M F × M F // p.1 * p.2 = p.2 * p.1} ≃
      (F × F) × {p : V F × V F // rel p.1 p.2} where
  toFun p := (((coords p.val.1).1, (coords p.val.2).1),
    ⟨((coords p.val.1).2, (coords p.val.2).2), (comm _ _).mp p.property⟩)
  invFun p := ⟨(coords.symm (p.1.1, p.2.val.1), coords.symm (p.1.2, p.2.val.2)),
    (comm _ _).mpr (by simp only [Equiv.apply_symm_apply]; exact p.2.property)⟩
  left_inv p := by simp
  right_inv p := by simp

lemma count (K : Type) [Field K] [Fintype K] :
    Nat.card {p : M K × M K // p.1 * p.2 = p.2 * p.1} =
      Fintype.card K ^ 6 + Fintype.card K ^ 5 - Fintype.card K ^ 3 := by
  classical
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun x (_ : x ∈ (Finset.univ : Finset (V K))) => fiber x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h
  have hv : Fintype.card (V K) = Fintype.card K ^ 3 := by simp [V]
  rw [hv] at h
  rw [Nat.card_congr splitPairs, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype rel),
    Fintype.card_sigma]
  apply Nat.eq_sub_of_add_eq
  calc
    _ = Fintype.card K * Fintype.card K *
        ((∑ x : V K, Fintype.card {y // rel x y}) + Fintype.card K) := by ring
    _ = _ := by rw [h]; ring

end OMA.Aux_mo_471756

theorem OMA.solution : type_of% @OMA.S_mo_471756.main := by
  exact OMA.Aux_mo_471756.count
