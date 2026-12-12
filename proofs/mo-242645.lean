import OMAStatements.S_mo_242645
import Mathlib

-- Problem: mo-242645
-- Upstream: https://mathoverflow.net/questions/242645
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped Fin.CommRing in
theorem OMA.solution : type_of% @OMA.S_mo_242645.main := by
  intro K _ O p hp hn hu m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 2 n]
  intro good I
  let L := Fin.last (n+1)
  let w := fun i : Fin (n+2) => if i = L then p else 1
  let P : Matrix (Fin (n+2)) (Fin (n+2)) K :=
    Matrix.of fun i j => if i+1 = j then w i else 0
  let Q : Matrix (Fin (n+2)) (Fin (n+2)) K :=
    Matrix.of fun i j => if j+1 = i then (w j)⁻¹ else 0
  have left (A : Matrix (Fin (n+2)) (Fin (n+2)) K) (i j) :
      (P * A) i j = w i * A (i+1) j := by
    simp [Matrix.mul_apply, P, ite_mul]
  have right (A : Matrix (Fin (n+2)) (Fin (n+2)) K) (i j) :
      (A * Q) i j = A i (j+1) * (w j)⁻¹ := by
    simp [Matrix.mul_apply, Q, mul_ite]
  have pq : P * Q = 1 := by
    ext i j
    rw [left, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      have hw : w i ≠ 0 := by unfold w; split <;> simp [hn]
      simp [Q, hw]
    · simp [Q, h, Ne.symm h]
  let T : Matrix.GeneralLinearGroup (Fin (n+2)) K :=
    ⟨P, Q, pq, mul_eq_one_comm.mp pq⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · have power (k : ℕ) (hk : k ≤ n+2) (i j : Fin (n+2)) :
        (P ^ k) i j = (if i.val + k < n+2 then 1 else p) *
          (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) (i + (k : Fin (n+2))) j := by
      induction k generalizing i with
      | zero => rw [Nat.cast_zero, add_zero, add_zero i, if_pos i.isLt, one_mul, pow_zero]
      | succ k ih =>
        rw [pow_succ', left, ih (by omega), ← mul_assoc, Nat.cast_succ,
          ← add_assoc, add_right_comm i 1, add_assoc i]
        congr 1
        unfold w L
        rw [Fin.val_add_one]
        split
        · subst i
          simp only [Fin.val_last, zero_add, if_pos (show k < n+2 by omega), mul_one, if_neg (show ¬ n+1+k+1 < n+2 by omega)]
        · simp only [one_mul, show ∀ a : ℕ, a+1+k = a+k+1 by intro a; omega]
    change P ^ (n+2) = _
    ext i j
    rw [power _ le_rfl]
    have hz : ((↑(n+2 : ℕ)) : Fin (n+2)) = 0 := by
      apply Fin.ext
      simp
    rw [hz, add_zero, if_neg (by omega)]
    rfl
  · have preserve (A : Matrix (Fin (n+2)) (Fin (n+2)) K) (ha : good A) :
        good (P * A * Q) := by
      have step (i j : Fin (n+2)) :
          (P * A * Q) i j ∈ O ∧
          (j < i → ∃ r ∈ O, (P * A * Q) i j = p * r) := by
        rw [right, left]
        have hi := Fin.val_add_one i
        have hj := Fin.val_add_one j
        unfold w L
        by_cases a : i = Fin.last (n+1) <;> by_cases b : j = Fin.last (n+1)
        · subst i
          subst j
          rw [if_pos rfl, mul_comm p, mul_assoc, mul_inv_cancel₀ hn, mul_one]
          exact ⟨ha.1 _ _, fun h => (lt_irrefl _ h).elim⟩
        · rw [if_pos a, if_neg b, inv_one, mul_one]
          exact ⟨O.mul_mem hp (ha.1 _ _), fun _ => ⟨_, ha.1 _ _, rfl⟩⟩
        · rw [if_neg a, if_pos b, one_mul]
          simp only [a, b, if_true, if_false] at hi hj
          obtain ⟨r, hr, eq⟩ := ha.2 (i+1) (j+1) (by rw [b, Fin.lt_def, hi, hj]; omega)
          rw [eq, mul_comm p, mul_assoc, mul_inv_cancel₀ hn, mul_one]
          exact ⟨hr, fun h => (not_lt_of_ge (b.symm ▸ Fin.le_last i) h).elim⟩
        · rw [if_neg a, if_neg b, one_mul, inv_one, mul_one]
          simp only [a, b, if_false] at hi hj
          exact ⟨ha.1 _ _, fun h => ha.2 _ _ (by rw [Fin.lt_def, hi, hj]; omega)⟩
      exact ⟨fun i j => (step i j).1, fun i j => (step i j).2⟩
    intro A hA
    refine ⟨preserve _ hA.1, ?_⟩
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact preserve _ hA.2
  · intro c A hA eq
    have z : (0 : Fin (n+2)) ≠ L := by simp [L, Fin.ext_iff]
    change c • P = A.val at eq
    have hc := hA.1.1 0 1
    rw [← eq] at hc
    simp [P, w, z] at hc
    have prod : (c • P) * A⁻¹.val = 1 := eq.symm ▸ A.val_inv
    have e := congrArg (fun B : Matrix (Fin (n+2)) (Fin (n+2)) K => B L L) prod
    change ((c • P) * A⁻¹.val) L L = _ at e
    rw [smul_mul_assoc, Matrix.smul_apply, left, Matrix.one_apply_eq] at e
    simp only [w, if_true, smul_eq_mul] at e
    apply hu
    have he : p⁻¹ = c * A⁻¹.val (L+1) L := by
      apply mul_left_cancel₀ hn
      rw [mul_inv_cancel₀ hn, mul_left_comm, e]
    rw [he]
    exact O.mul_mem hc (hA.2.1 _ _)
