import OMAStatements.S_minimum_symmetric_qubit_code_three_errors
import Mathlib
-- ID: minimum-symmetric-qubit-code-three-errors
-- UTC: 2026-12-23T16:15:55Z
-- SHA: 71ddd16cc86959f037c87322802369a8f4dd5cf5
-- Upstream main: f08375248bc516d48ac65ab0622820cb107592b1
-- Model: GPT-6

-- This proves the Singleton bound. Excluding lengths 13 through 36
-- using symmetry and constructing a length-37 code remain open here.

open OMA.S_minimum_symmetric_qubit_code_three_errors
open scoped Matrix ComplexOrder
open Finset

-- Convert local Pauli tests to matrix units on any set of at most six sites.
theorem OMA.partial_1 {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (e : (Fin n → Bool) ≃ A × B) (p : Fin n → Prop) [DecidablePred p]
    (hp : (univ.filter p).card ≤ 6)
    (ha : ∀ x y, (e x).1 = (e y).1 ↔ ∀ i, p i → x i = y i)
    (hb : ∀ x y, (e x).2 = (e y).2 ↔ ∀ i, ¬p i → x i = y i)
    (u v w z : (Fin n → Bool) → ℂ)
    (h : ∀ P, pauliWeight P ≤ 6 →
      innerProd u (applyPauli P v) = innerProd w (applyPauli P z))
    (r s : A) :
    ∑ b, star (u (e.symm (r,b))) * v (e.symm (s,b)) =
    ∑ b, star (w (e.symm (r,b))) * z (e.symm (s,b)) := by
  classical
  let b₀ := (e (fun _ => false)).2
  let R := e.symm (r,b₀)
  let S := e.symm (s,b₀)
  let d : Bool → Bool → Pauli → ℂ := fun a b P =>
    match P with
    | .I => if a = b then 1/2 else 0
    | .X => if a = b then 0 else 1/2
    | .Y => if a = b then 0 else if a then -Complex.I/2 else Complex.I/2
    | .Z => if a = b then (if a then -1/2 else 1/2) else 0
  let k := fun (P : Pauli) (a b : Bool) =>
    if pauliFlip P a = b then pauliPhase P (pauliFlip P a) else 0
  have U : (univ : Finset Pauli) = {.I,.X,.Y,.Z} := rfl
  have loc (a b x y : Bool) :
      ∑ P, d a b P * k P x y = if x = a ∧ y = b then 1 else 0 := by
    cases a <;> cases b <;> cases x <;> cases y <;>
      norm_num [U, d, k, pauliFlip, pauliPhase, show Pauli.I ≠ .X by decide,
        show Pauli.I ≠ .Y by decide, show Pauli.I ≠ .Z by decide,
        show Pauli.X ≠ .Y by decide, show Pauli.X ≠ .Z by decide,
        show Pauli.Y ≠ .Z by decide, Complex.I_mul_I] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  let t := fun i P => if p i then d (R i) (S i) P else if P = .I then (1:ℂ) else 0
  let T := fun (P : Fin n → Pauli) => ∏ i, t i (P i)
  have ker (x y : Fin n → Bool) :
      ∑ P : Fin n → Pauli, T P * ∏ i, k (P i) (x i) (y i) =
      if (e x).1 = r ∧ (e y).1 = s ∧ (e x).2 = (e y).2 then (1:ℂ) else 0 := by
    let q := fun i => if p i then x i = R i ∧ y i = S i else x i = y i
    have eq : (∀ i, q i) ↔ (e x).1 = r ∧ (e y).1 = s ∧ (e x).2 = (e y).2 := by
      have hr : r = (e R).1 := by simp [R]
      have hs : s = (e S).1 := by simp [S]
      rw [hr, hs, ha, ha, hb]
      constructor
      · intro H
        exact ⟨fun i hi => (show x i = R i ∧ y i = S i from by simpa [q, hi] using H i).1,
          fun i hi => (show x i = R i ∧ y i = S i from by simpa [q, hi] using H i).2,
          fun i hi => by simpa [q, hi] using H i⟩
      · rintro ⟨l,m,o⟩ i
        by_cases hi : p i
        · simpa [q, hi] using And.intro (l i hi) (m i hi)
        · simpa [q, hi] using o i hi
    simp only [T, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i P => t i P * k P (x i) (y i))]
    simp only [← eq]
    have L (i : Fin n) : ∑ P, t i P * k P (x i) (y i) = if q i then 1 else 0 := by
      by_cases hi : p i
      · simpa [t, hi, q] using loc (R i) (S i) (x i) (y i)
      · by_cases hh : x i = y i <;> simp [t, hi, q, ite_mul, k, pauliFlip, pauliPhase, hh]
    simp_rw [L]
    split_ifs with H
    · exact prod_eq_one fun i _ => if_pos (H i)
    · obtain ⟨i,hi⟩ := not_forall.mp H
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  have expand (f g : (Fin n → Bool) → ℂ) :
      ∑ P, T P * innerProd f (applyPauli P g) =
      ∑ b, star (f (e.symm (r,b))) * g (e.symm (s,b)) := by
    have act (P : Fin n → Pauli) (x : Fin n → Bool) :
        applyPauli P g x = ∑ y : Fin n → Bool, (∏ i, k (P i) (x i) (y i)) * g y := by
      rw [sum_eq_single (fun i => pauliFlip (P i) (x i))]
      · simp [applyPauli, k]
      · intro y _ hy
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
        exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi))) _
      · simp
    unfold innerProd
    simp_rw [act, mul_sum]
    rw [sum_comm]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    -- Collect the Pauli coefficients before evaluating the kernel.
    simp_rw [show ∀ (P : Fin n → Pauli) (a : A) (y : Fin n → Bool),
      T P * (star (f (e.symm (a,b))) * ((∏ i, k (P i) (e.symm (a,b) i) (y i)) * g y)) =
      (T P * ∏ i, k (P i) (e.symm (a,b) i) (y i)) * (star (f (e.symm (a,b))) * g y)
      from fun _ _ _ => by ring]
    rw [sum_comm]
    simp_rw [show ∀ a : A, (∑ P : Fin n → Pauli, ∑ y : Fin n → Bool,
      (T P * ∏ i, k (P i) (e.symm (a,b) i) (y i)) * (star (f (e.symm (a,b))) * g y)) =
      ∑ y : Fin n → Bool, ∑ P : Fin n → Pauli,
      (T P * ∏ i, k (P i) (e.symm (a,b) i) (y i)) * (star (f (e.symm (a,b))) * g y)
      from fun _ => sum_comm, ← sum_mul, ker, Equiv.apply_symm_apply]
    rw [sum_eq_single r]
    · rw [sum_eq_single (e.symm (s,b))]
      · simp
      · intro y _ hy
        have hn : ¬((e y).1 = s ∧ b = (e y).2) := fun H =>
          hy (e.injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext H.1 H.2.symm))
        simp [hn]
      · simp
    · intro a _ ha'
      simp [ha']
    · simp
  rw [← expand, ← expand]
  apply sum_congr rfl
  intro P _
  by_cases ht : T P = 0
  · simp [ht]
  have hw : pauliWeight P ≤ 6 := by
    apply le_trans (card_le_card _) hp
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hn
    exact ht (prod_eq_zero (mem_univ i) (by simp [t, hn, (mem_filter.mp hi).2]))
  rw [h P hw]

-- The two complementary erasure tests imply the quantum Singleton bound.
theorem OMA.partial_2 {n : ℕ} (H : Admissible n) : 13 ≤ n := by
  classical
  by_contra! hn
  obtain ⟨c, norm, _, kl⟩ := H
  obtain ⟨D, _, hd⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := min n 6) (by simp)
  let p := fun i => i ∈ D
  have hp : (univ.filter p).card = min n 6 := by simp [p, hd]
  have hq : (univ.filter (fun i => ¬p i)).card ≤ 6 := by
    have H := card_filter_add_card_filter_not (s := univ) p
    rw [card_fin, hp] at H
    omega
  let A := {i // p i} → Bool
  let B := {i // ¬p i} → Bool
  let e : (Fin n → Bool) ≃ A × B := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  have ha (x y) : (e x).1 = (e y).1 ↔ ∀ i, p i → x i = y i := by
    exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.property⟩
  have hb (x y) : (e x).2 = (e y).2 ↔ ∀ i, ¬p i → x i = y i := by
    exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.property⟩
  let M : Fin 2 → Matrix A B ℂ := fun j => Matrix.of fun a b => c j (e.symm (a,b))
  have diag : M 0 * (M 0)ᴴ = M 1 * (M 1)ᴴ := by
    ext a b
    have H := OMA.partial_1 e p (hp.le.trans (min_le_right _ _)) ha hb
      (c 0) (c 0) (c 1) (c 1) (by
        intro P hP
        obtain ⟨l,hl⟩ := kl P hP
        simp [hl]) b a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply]
    simpa only [mul_comm] using H
  have cross : (M 0)ᴴ * M 1 = 0 := by
    ext a b
    have H := OMA.partial_1 (e.trans (Equiv.prodComm A B)) (fun i => ¬p i) hq hb
      (fun x y => by simpa using ha x y)
      (c 0) (c 1) 0 0 (by
        intro P hP
        obtain ⟨l,hl⟩ := kl P hP
        rw [hl]
        simp [innerProd]
        ) a b
    simpa [Matrix.mul_apply, M] using H
  have zero : M 1 = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    apply (Matrix.self_mul_conjTranspose_mul_eq_zero (M 1) (M 1)).mp
    rw [← diag, Matrix.mul_assoc, cross, Matrix.mul_zero]
  have z : c 1 = 0 := by
    funext x
    have h := congrArg (fun N : Matrix A B ℂ => N (e x).1 (e x).2) zero
    simpa [M] using h
  have h := norm 1 1
  simp [z, innerProd] at h
