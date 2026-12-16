import OMAStatements.S_mo_287146
import Mathlib

-- Problem: mo-287146
-- Upstream: https://mathoverflow.net/questions/287146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_287146

theorem aux_finSum {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]

theorem aux_finProd_pos {n : Nat} (a : Fin n → Nat) (h : ∀ i, 0 < a i) : 0 < finProd a := by
  induction n with
  | zero => simp [finProd]
  | succ m ih =>
    rw [finProd]
    exact mul_pos (ih _ fun i => h _) (by exact_mod_cast h _)

theorem aux_prodExcept {n : Nat} (a : Fin n → Nat) (i : Fin n) :
    (a i : Int) * prodExcept a i = finProd a := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rw [prodExcept, finProd]
    split_ifs with hi
    · have h := ih (fun j : Fin m => a j.castSucc) ⟨i.val, hi⟩
      rw [← h]
      have e : (Fin.castSucc ⟨i.val, hi⟩ : Fin (m+1)) = i := by ext; simp
      simp only [e]
      ring
    · have e : i = Fin.last m := by
        apply Fin.ext
        have := i.isLt
        simp only [Fin.val_last]
        omega
      rw [e, mul_comm]

theorem aux_sumSq_nonneg (l : List Nat) : 0 ≤ sumSq l := by
  induction l with
  | nil => simp [sumSq]
  | cons m ms ih => rw [sumSq]; positivity

theorem aux_sumSq_zero (l : List Nat) (h : sumSq l = 0) : ∀ m ∈ l, m = 0 := by
  induction l with
  | nil => simp
  | cons m ms ih =>
    rw [sumSq] at h
    have h1 := aux_sumSq_nonneg ms
    have h2 : (0 : Int) ≤ (m : Int) * m := by positivity
    have h3 : (m : Int) * m = 0 := by linarith
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · simpa using h3
    · exact ih (by linarith) k hk

theorem aux_energy {n : Nat} (w : Fin n → Fin n → Int) (a : Fin n → Nat) (z : Fin n → Int)
    (hs : ∀ i j, w i j = w j i) (hf : ∀ i, finSum (fun j => w i j * (a j : Int)) = 0) :
    2 * finProd a * finProd a * fibSelf w z = -(fibEnergy w a z) := by
  simp only [fibSelf, fibEnergy, aux_finSum] at *
  have h1 : ∑ i, ∑ j, w i j * (a i : Int) * (a j : Int) * (prodExcept a i * z i) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have : ∑ j, w i j * (a i : Int) * (a j : Int) * (prodExcept a i * z i) ^ 2
        = (∑ j, w i j * (a j : Int)) * ((a i : Int) * (prodExcept a i * z i) ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hf, zero_mul]
  have h2 : ∑ i, ∑ j, w i j * (a i : Int) * (a j : Int) * (prodExcept a j * z j) ^ 2 = 0 := by
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]; ring
  have h3 : ∑ i, ∑ j, w i j * (a i : Int) * (a j : Int) *
      (prodExcept a i * z i - prodExcept a j * z j) *
      (prodExcept a i * z i - prodExcept a j * z j)
      = ∑ i, ∑ j, w i j * (a i : Int) * (a j : Int) * (prodExcept a i * z i) ^ 2
        + ∑ i, ∑ j, w i j * (a i : Int) * (a j : Int) * (prodExcept a j * z j) ^ 2
        - 2 * finProd a * finProd a * ∑ i, ∑ j, w i j * z i * z j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : 2 * finProd a * finProd a * (w i j * z i * z j)
        = 2 * ((a i : Int) * prodExcept a i) * ((a j : Int) * prodExcept a j)
          * (w i j * z i * z j) := by
      rw [aux_prodExcept, aux_prodExcept]
    rw [e]; ring
  rw [h3, h1, h2]; ring

theorem OMA.solution : type_of% @OMA.S_mo_287146.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S C
    have key : ∀ x, S.intPair (deltaDiv S C) x
        = 2 * (S.intPair C.K x + (S.intPair C.D x + S.intPair C.D' x)) := by
      intro x
      rw [deltaDiv, S.int_smul_left, S.int_add_left, S.int_add_left]
    have hD : S.intPair (deltaDiv S C) C.D = 0 := by
      rw [key, C.K_D, C.D_sq, S.int_symm C.D' C.D, C.D_D']; rfl
    have hD' : S.intPair (deltaDiv S C) C.D' = 0 := by
      rw [key, C.K_D', C.D'_sq, C.D_D']; rfl
    have hK : S.intPair (deltaDiv S C) C.K = 0 := by
      rw [key, C.K_sq, S.int_symm C.D C.K, S.int_symm C.D' C.K, C.K_D, C.K_D']; rfl
    refine ⟨?_, ?_, hD, hD'⟩
    · intro c
      rw [key]
      have h1 := C.K_nef c
      have h2 := C.D_nef c
      have h3 := C.D'_nef c
      linarith
    · rw [key, S.int_symm C.K, S.int_symm C.D, S.int_symm C.D', hD, hD', hK]; rfl
  · intro S m
    have h1 := m.delta_eq m.Delta
    have h2 := m.delta_eq m.M
    have h3 := m.delta_eq m.Phi
    rw [S.int_symm m.M m.Delta, S.int_symm m.Phi m.Delta, m.delta_sq_zero] at h1
    rw [S.int_symm m.Phi m.M] at h2
    have h4 := m.delta_nef_Phi
    have h5 := m.M_nef_Phi
    have h6 := m.blowup_formula
    rw [m.mtilde_sq_zero] at h6
    have h7 := aux_sumSq_nonneg m.mults
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      aux_sumSq_zero _ (by linarith), ?_⟩
    intro D d1 d2 d3
    have h8 := m.delta_eq D
    rw [S.int_symm m.Delta, S.int_symm m.M, S.int_symm m.Phi] at h8
    linarith
  · intro n w a z hs hw ha hf
    have hE := aux_energy w a z hs hf
    have hP := aux_finProd_pos a ha
    have hterm : ∀ i j, 0 ≤ w i j * (a i : Int) * (a j : Int) *
        (prodExcept a i * z i - prodExcept a j * z j) *
        (prodExcept a i * z i - prodExcept a j * z j) := by
      intro i j
      by_cases h : i = j
      · subst h; simp
      · have := hw i j h
        rw [mul_assoc _ (_ - _) (_ - _)]
        exact mul_nonneg (by positivity) (mul_self_nonneg _)
    have hEn : 0 ≤ fibEnergy w a z := by
      simp only [fibEnergy, aux_finSum]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
    have hPP : 0 < 2 * finProd a * finProd a := by positivity
    refine ⟨hE, ?_, ?_⟩
    · by_contra h
      have := mul_pos hPP (not_le.1 h)
      linarith
    · intro h0 i j _ hwij
      rw [h0, mul_zero] at hE
      have hz : fibEnergy w a z = 0 := by linarith
      simp only [fibEnergy, aux_finSum] at hz
      have hz1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)).1 hz i (Finset.mem_univ _)
      have hz2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hterm i j)).1 hz1 j (Finset.mem_univ _)
      have hai : (0 : Int) < a i := by exact_mod_cast ha i
      have haj : (0 : Int) < a j := by exact_mod_cast ha j
      have hc : w i j * (a i : Int) * (a j : Int) ≠ 0 := by positivity
      rw [mul_assoc _ (_ - _) (_ - _)] at hz2
      have hu := mul_self_eq_zero.1 ((mul_eq_zero.1 hz2).resolve_left hc)
      have e1 := aux_prodExcept a i
      have e2 := aux_prodExcept a j
      apply mul_left_cancel₀ hP.ne'
      calc finProd a * ((a j : Int) * z i)
          = ((a i : Int) * prodExcept a i) * ((a j : Int) * z i) := by rw [e1]
        _ = ((a j : Int) * prodExcept a j) * ((a i : Int) * z j) := by
            linear_combination (a i : Int) * (a j : Int) * hu
        _ = finProd a * ((a i : Int) * z j) := by rw [e2]
