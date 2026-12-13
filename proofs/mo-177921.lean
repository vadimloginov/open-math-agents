import OMAStatements.S_mo_177921
import Mathlib

-- Problem: mo-177921
-- Upstream: https://mathoverflow.net/questions/177921
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_177921
namespace OMA.Aux_mo_177921

def w (t : ℕ) : ℚ := -(-1 : ℚ)^t * t

lemma wz : w 0 = 0 := by simp [w]

lemma ws (t : ℕ) : w (t+1) = (-1 : ℚ)^t * ((t+1 : ℕ) : ℚ) := by
  simp [w, pow_succ]

lemma recw (t : ℕ) : w t + 2 * w (t+1) + w (t+2) = 0 := by
  simp only [w, pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

variable {n : ℕ}

lemma entry (i j : Fin n) : cotangentEntry n i j = w (i.val+1+j.val-n) := by
  unfold cotangentEntry
  split
  · rw [show i.val+1+j.val-n = i.val+j.val-n+1 by omega, ws]
  · rw [show i.val+1+j.val-n = 0 by omega, wz]

def p (t : ℕ) (j : Fin n) : ℚ :=
  w (t+j.val-n) - w t * w (j.val+1) / w (n+1)

lemma pm (i j : Fin n) : pluckerMatrix n i j = p (i.val+1) j := by
  unfold pluckerMatrix p zeroSectionWeight
  rw [entry, ws i.val, ws j.val, ws n, pow_succ]
  ring

lemma pz (j : Fin n) : p 0 j = 0 := by
  simp [p, wz, Nat.sub_eq_zero_of_le j.isLt.le]

lemma pend (j : Fin n) : p (n+1) j = 0 := by
  have hn : w (n+1) ≠ 0 := by rw [ws]; positivity
  unfold p
  rw [show n+1+j.val-n = j.val+1 by omega, mul_comm, mul_div_cancel_right₀ _ hn, sub_self]

lemma step (i j : Fin n) :
    w (i.rev.val+j.val-n) + 2 * w (i.rev.val+1+j.val-n) +
      w (i.rev.val+2+j.val-n) = if i = j then 1 else 0 := by
  rw [Fin.val_rev]
  split
  · subst j
    rw [show n-(i.val+1)+i.val-n = 0 by omega,
        show n-(i.val+1)+1+i.val-n = 0 by omega,
        show n-(i.val+1)+2+i.val-n = 1 by omega]
    norm_num [w]
  · by_cases h : j.val < i.val
    · rw [show n-(i.val+1)+j.val-n = 0 by omega,
          show n-(i.val+1)+1+j.val-n = 0 by omega,
          show n-(i.val+1)+2+j.val-n = 0 by omega]
      norm_num [w]
    · rw [show n-(i.val+1)+1+j.val-n = n-(i.val+1)+j.val-n+1 by omega,
          show n-(i.val+1)+2+j.val-n = n-(i.val+1)+j.val-n+2 by omega, recw]

lemma select (j : Fin n) (t : ℕ) (ht : t ≤ n+1) :
    (∑ k : Fin n, if k.val+1 = t then p (k.val+1) j else 0) = p t j := by
  by_cases h : t = 0
  · subst t
    simp [pz]
  by_cases he : t = n+1
  · subst t
    rw [pend]
    exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  let a : Fin n := ⟨t-1, by omega⟩
  have ha : a.val+1 = t := by dsimp [a]; omega
  rw [Finset.sum_eq_single a, ha, if_pos rfl]
  · intro b _ hb
    exact if_neg (by omega)
  · simp

lemma inv (n : ℕ) : pluckerInvMatrix n * pluckerMatrix n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have term (k : Fin n) : pluckerInvMatrix n i k * pluckerMatrix n k j =
      (if k.val+1 = i.rev.val then p (k.val+1) j else 0) +
      2 * (if k.val+1 = i.rev.val+1 then p (k.val+1) j else 0) +
      (if k.val+1 = i.rev.val+2 then p (k.val+1) j else 0) := by
    rw [pm, Fin.val_rev]
    unfold pluckerInvMatrix
    split_ifs <;> first | omega | ring
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [select j _ (by omega), select j _ (by omega), select j _ (by omega)]
  unfold p
  rw [← step i j]
  linear_combination -(w (j.val+1) / w (n+1)) * recw i.rev.val

lemma symmP (n : ℕ) :
    (pluckerMatrix n).submatrix Fin.revPerm Fin.revPerm = pluckerMatrix n := by
  have h : (pluckerInvMatrix n).submatrix Fin.revPerm Fin.revPerm =
      pluckerInvMatrix n := by
    ext i j
    change pluckerInvMatrix n i.rev j.rev = _
    unfold pluckerInvMatrix
    rw [Fin.val_rev, Fin.val_rev]
    split_ifs <;> first | rfl | omega
  have hh := Matrix.submatrix_mul_equiv (pluckerInvMatrix n) (pluckerMatrix n)
    Fin.revPerm Fin.revPerm Fin.revPerm
  rw [h, inv, Matrix.submatrix_one_equiv] at hh
  exact left_inv_eq_right_inv (mul_eq_one_comm.mp hh) (inv n)

lemma pairing (c d : Fin n → ℚ) : pluckerPairing n c d =
    ∑ i, ∑ j, c i * pluckerMatrix n i j * d j := by
  unfold pluckerPairing cotangentPairing zeroSectionPairing pluckerMatrix
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma dual (c : Fin n → ℚ) (i : Fin n) : gkzDual n c i = c (Fin.revPerm i) := by
  apply congrArg c
  change _ = i.rev
  ext
  rw [Fin.val_rev]
  dsimp
  omega

lemma col (c : Fin n → ℚ) (k : Fin n) :
    cotangentPairing n c (stdBasis n k) = ∑ i, c i * cotangentEntry n i k := by
  simp [cotangentPairing, stdBasis]

lemma degree (hn : 2 ≤ n) (c : Fin n → ℚ) :
    c ⟨0, by omega⟩ =
      zeroSectionPairing n c +
      2 * cotangentPairing n c (stdBasis n ⟨n - 1, by omega⟩) +
      cotangentPairing n c (stdBasis n ⟨n - 2, by omega⟩) := by
  let a : Fin n := ⟨0, by omega⟩
  rw [col, col]
  unfold zeroSectionPairing
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j : Fin n, (if a = j then (1 : ℚ) else 0) * c j := by simp [a]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← step a j, entry, entry, Fin.val_rev]
      change (w (n-(0+1)+j.val-n) + 2*w (n-(0+1)+1+j.val-n) +
        w (n-(0+1)+2+j.val-n)) * c j =
        zeroSectionWeight n j * c j + 2 * (c j * w (j.val+1+(n-1)-n)) +
        c j * w (j.val+1+(n-2)-n)
      rw [show n-(0+1)+j.val-n = j.val+1+(n-2)-n by omega,
          show n-(0+1)+1+j.val-n = j.val+1+(n-1)-n by omega,
          show n-(0+1)+2+j.val-n = j.val+1 by omega, ws j.val]
      unfold zeroSectionWeight
      ring

end OMA.Aux_mo_177921
open OMA.Aux_mo_177921

theorem OMA.solution : type_of% @OMA.S_mo_177921.main := by
  refine ⟨?_, ?_, fun n _ => ⟨inv n, mul_eq_one_comm.mp (inv n)⟩, fun _ => degree, ?_⟩
  · intro n hn
    let a : Fin n := ⟨n-1, by omega⟩
    let b : Fin n := ⟨0, by omega⟩
    have h : gkzDual n (stdBasis n a) = stdBasis n b := by
      funext i
      unfold gkzDual stdBasis
      simp only [a, b, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    change cotangentPairing n (stdBasis n a) (stdBasis n a) ≠
      cotangentPairing n (gkzDual n (stdBasis n a)) (gkzDual n (stdBasis n a)) ∧
      zeroSectionPairing n (stdBasis n a) ≠ zeroSectionPairing n (gkzDual n (stdBasis n a))
    rw [h, col, col]
    simp [stdBasis, zeroSectionPairing]
    constructor
    · unfold cotangentEntry
      rw [if_pos (by dsimp [a]; omega), if_neg (by dsimp [b]; omega)]
      positivity
    · intro he
      have hab := congrArg abs he
      simp [zeroSectionWeight, a, b, abs_mul, abs_pow] at hab
      have hnq : (1 : ℚ) ≤ ↑(n-1) := by exact_mod_cast (show 1 ≤ n-1 by omega)
      rw [abs_of_nonneg (by positivity)] at hab
      linarith
  · intro n c d _
    rw [pairing, pairing, ← Equiv.sum_comp (Fin.revPerm (n := n))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
    apply Finset.sum_congr rfl
    intro j _
    rw [dual, dual, show pluckerMatrix n (Fin.revPerm i) (Fin.revPerm j) =
      pluckerMatrix n i j from congrFun (congrFun (symmP n) i) j]
  · intro c d δ κ hd hz
    have h := degree (n := 2) (by decide) c
    rw [col, col, hz] at h
    norm_num [Fin.sum_univ_two, cotangentEntry] at h
    change c 1 = d at hd
    change c 0 = _
    linarith
