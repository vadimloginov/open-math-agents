import OMAStatements.S_mo_311115
import Mathlib

-- Problem: mo-311115
-- Upstream: https://mathoverflow.net/questions/311115
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_311115
open OMA.S_mo_311115
variable {n : ℕ}
abbrev E (n : ℕ) := ExteriorAlgebra ℝ (DarbouxSpace n)

lemma swap (x y : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
    -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

lemma central (x : DarbouxSpace n) (i : Fin n) :
    Commute (ExteriorAlgebra.ι ℝ x) (pairForm i) := by
  unfold Commute SemiconjBy pairForm eForm fForm
  rw [← mul_assoc, swap x, neg_mul, mul_assoc, swap x, mul_neg, neg_neg, mul_assoc]

lemma pc (i j : Fin n) : Commute (pairForm i) (pairForm j) :=
  (central _ j).mul_left (central _ j)

lemma ek (i : Fin n) : eForm i * pairForm i = 0 := by
  simp [pairForm, ← mul_assoc, eForm]

lemma fk (i : Fin n) : fForm i * pairForm i = 0 := by
  rw [(show Commute (fForm i) (pairForm i) from central _ i).eq]
  simp [pairForm, mul_assoc, fForm]

lemma pk (i : Fin n) : pairForm i * pairForm i = 0 := by
  change eForm i * fForm i * pairForm i = _
  rw [mul_assoc, fk, mul_zero]

noncomputable def V (l : List (Fin n)) := (l.map pairForm).prod
noncomputable def S (l : List (Fin n)) := (l.map pairForm).sum
noncomputable def H (l : List (Fin n)) :=
  (l.map fun i => V (l.filter (· ≠ i))).sum

lemma vc (a : Fin n) (l : List (Fin n)) : V (a :: l) = pairForm a * V l := by
  simp [V]

lemma hc (a : Fin n) (l : List (Fin n)) (ha : a ∉ l) :
    H (a :: l) = V l + pairForm a * H l := by
  have hf : l.filter (· ≠ a) = l := List.filter_eq_self.mpr fun b hb =>
    decide_eq_true (show b ≠ a from fun h => ha (h ▸ hb))
  unfold H
  rw [List.map_cons, List.sum_cons, List.filter_cons, if_neg (by simp), hf,
    ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro b hb
  have h : a ≠ b := fun e => ha (e ▸ hb)
  simp [h, vc]

lemma kill (i : Fin n) (l : List (Fin n)) (hi : i ∈ l) :
    pairForm i * V l = 0 := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [vc]
    rcases List.mem_cons.mp hi with rfl | h
    · rw [← mul_assoc, pk, zero_mul]
    · rw [(pc i a).left_comm, ih h, mul_zero]

lemma pairing (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) (hi : i ∈ l) :
    pairForm i * H l = V l := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    rw [hc a l ha, mul_add, vc]
    rcases List.mem_cons.mp hi with rfl | h
    · rw [← mul_assoc (pairForm i) (pairForm i), pk, zero_mul, add_zero]
    · rw [kill i l h, zero_add, (pc i a).left_comm, ih ht h]

lemma expandPow (x y : E n) (h : Commute x y) (hx : x * x = 0) (k : ℕ) :
    (x + y) ^ (k+1) = y ^ (k+1) + (k+1) • (x * y ^ k) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [pow_succ (x+y), ih, add_mul, mul_add, (h.pow_right _).eq.symm,
      smul_mul_assoc, mul_add, mul_assoc x, (h.pow_right _).eq.symm,
      ← mul_assoc x x, hx, zero_mul, zero_add, mul_assoc x, ← pow_succ,
      ← pow_succ, add_comm (x * _), add_assoc, succ_nsmul (n := k+1), add_comm (x * _) ((k+1) • _)]

lemma top (l : List (Fin n)) (hl : l.Nodup) {k : ℕ} (hk : l.length = k+1)
    (hs : S l ^ k = k.factorial • H l) :
    S l ^ (k+1) = (k+1).factorial • V l := by
  have hh : S l * H l = (k+1) • V l := by
    unfold S
    rw [← List.sum_map_mul_right, List.map_congr_left (g := fun _ => V l)
      (fun i hi => pairing i l hl hi), List.map_const', List.sum_replicate, hk]
  rw [pow_succ', hs, mul_smul_comm, hh, smul_smul, Nat.factorial_succ, Nat.mul_comm]

lemma powers (l : List (Fin n)) (hl : l.Nodup) (k : ℕ) (hk : l.length = k+1) :
    S l ^ k = k.factorial • H l := by
  induction k generalizing l with
  | zero =>
    match l with
    | [] => simp at hk
    | [a] => simp [H, V]
    | a :: b :: t => simp at hk
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons a t =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
      have htlen := Nat.succ.inj hk
      have hs := ih t ht htlen
      have h : Commute (pairForm a) (S t) := by
        apply Commute.list_sum_right
        intro b hb
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
        exact pc a i
      rw [show S (a :: t) = pairForm a + S t by simp [S], expandPow _ _ h (pk a),
        top t ht htlen hs, hs, mul_smul_comm, smul_smul, hc a t ha, smul_add,
        Nat.factorial_succ]

lemma cross (i j : Fin n) (x y : E n) (hx : x * pairForm i = 0)
    (hy : y * pairForm j = 0) (hc' : Commute y (pairForm i)) (hij : i ≠ j) :
    x * y * H (List.finRange n) = 0 := by
  unfold H
  rw [← List.sum_map_mul_left]
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
  have hd := (List.nodup_finRange n).filter (fun b => decide (b ≠ a))
  by_cases hj : j = a
  · subst a
    rw [← pairing i _ hd (by simp [hij]), ← mul_assoc, mul_assoc x y,
      hc'.eq, ← mul_assoc x, hx, zero_mul, zero_mul]
  · rw [← pairing j _ hd (by simp [hj]), ← mul_assoc, mul_assoc x y,
      hy, mul_zero, zero_mul]

end OMA.Aux_mo_311115

open OMA.S_mo_311115 OMA.Aux_mo_311115

theorem OMA.solution : type_of% @OMA.S_mo_311115.main := by
  constructor
  · intro n hn
    have hl := List.nodup_finRange n
    have hk : (List.finRange n).length = n-1+1 := by rw [List.length_finRange]; omega
    have hs := powers _ hl _ hk
    have ht := top _ hl hk hs
    rw [Nat.sub_add_cancel hn] at ht
    refine ⟨?_, ?_, fun i => pairing i _ hl (List.mem_finRange i), ?_, ?_, ?_⟩
    · rw [Nat.cast_smul_eq_nsmul]
      exact ht
    · change _ • S (List.finRange n) ^ (n-1) = H (List.finRange n)
      rw [hs, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]
    · intro i j
      by_cases h : i = j
      · subst j
        simp [eForm]
      exact cross i j _ _ (ek i) (ek j) (central _ i) h
    · intro i j
      by_cases h : i = j
      · subst j
        simp [fForm]
      exact cross i j _ _ (fk i) (fk j) (central _ i) h
    · intro i j h
      exact cross i j _ _ (ek i) (fk j) (central _ i) h
  · intro A _ _ d star s c n ω hd h1 hω hstar
    have hp (k : ℕ) : d (ω ^ k) = 0 := by
      induction k with
      | zero => simpa using h1
      | succ k ih => rw [pow_succ, hd, ih, hω, zero_mul, mul_zero, add_zero]
    have hz : d (star ω) = 0 := by rw [hstar, map_smul, hp, smul_zero]
    simp [hz, hω]
