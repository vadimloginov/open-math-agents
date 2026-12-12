import OMAStatements.S_mo_173009
import Mathlib

-- Problem: mo-173009
-- Upstream: https://mathoverflow.net/questions/173009
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_173009

namespace OMA.Aux_mo_173009

lemma swap {K : Type} [Field K] (x : K) (n : ℕ) (z : ℤ) :
    (x ^ n) ^ z = (x ^ z) ^ n := by
  simpa only [zpow_natCast] using zpow_comm x (n : ℤ) z

lemma factor {K : Type} [Field K] {m r : ℕ} {c : Fin (m + 1) → ℕ}
    (D : ∀ i, Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) :
    twistedComplexDet (twistByLocalSystem D M) =
      complexDet D ^ r * ∏ i, (M i).det ^ ((-1 : ℤ) ^ i.val * (c i : ℤ)) := by
  simp only [twistedComplexDet, twistByLocalSystem, Matrix.det_kronecker,
    Fintype.card_fin, mul_zpow, swap, Finset.prod_mul_distrib, complexDet,
    zpow_mul, zpow_natCast, Finset.prod_pow]

lemma sign (m : ℕ) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ i.val * (-1) = (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ i.rev.val := by
  have h : m + 1 + i.rev.val = i.val + 1 + (i.rev.val + i.rev.val) := by
    simp only [Fin.val_rev]
    omega
  rw [← pow_add, h, pow_add, (show Even (i.rev.val + i.rev.val) from
    ⟨i.rev.val, rfl⟩).neg_one_pow, mul_one, pow_succ]

lemma flipSign {m : ℕ} (hm : m % 2 = 1) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ i.rev.val = -((-1 : ℤ) ^ i.val) := by
  have he : Even (m + 1) := ⟨m / 2 + 1, by omega⟩
  simpa only [he.neg_one_pow, one_mul, mul_neg_one] using (sign m i).symm

lemma dual {K : Type} [Field K] {m : ℕ} (hm : m % 2 = 1)
    (f : Fin (m + 1) → K) (hf : ∀ i, f i ≠ 0) (hs : ∀ i, f i.rev = f i) :
    (∏ i, f i ^ ((-1 : ℤ) ^ i.val)) ^ 2 = 1 := by
  let g := fun i => f i ^ ((-1 : ℤ) ^ i.val)
  change (∏ i, g i) ^ 2 = 1
  rw [sq]
  conv_lhs => rhs; rw [← Equiv.prod_comp Fin.revPerm g]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  simp only [g, Fin.revPerm_apply, hs, flipSign hm, zpow_neg]
  exact mul_inv_cancel₀ (zpow_ne_zero _ (hf i))

end OMA.Aux_mo_173009

open OMA.Aux_mo_173009

theorem OMA.solution : type_of% @OMA.S_mo_173009.main := by
  refine ⟨?_, ?_, ?_, sign, ?_, ?_, ?_⟩
  · intro K _ m c
    refine ⟨?_, ?_, ?_⟩
    · simp [complexDet]
    · intro A B
      simp only [complexDet, Matrix.det_mul, mul_zpow, Finset.prod_mul_distrib]
    · intro D
      simp [complexDet]
  · intro K _ m r c D M
    refine ⟨factor D M, fun hr => ?_⟩
    let L : Fin (m + 1) → Matrix (Fin 1) (Fin 1) K := fun i _ _ => (M i).det
    change _ = _ * twistedComplexDet (twistByLocalSystem D L)
    rw [factor, factor, pow_one, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
    have hL : ∀ i, (L i).det = (M i).det := fun i => Matrix.det_fin_one (L i)
    simp only [hL]
  · intro K _ m r c D M h
    rw [factor, complexEulerChar]
    congr 1
    generalize (Finset.univ : Finset (Fin (m + 1))) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ h]
  · intro m c hm hc
    have e := Equiv.sum_comp Fin.revPerm (fun i => (-1 : ℤ) ^ i.val * (c i : ℤ))
    simp only [Fin.revPerm_apply, hc, flipSign hm, neg_mul, Finset.sum_neg_distrib] at e
    unfold complexEulerChar
    omega
  · intro K _ m c D hm hn hs
    exact dual hm (fun i => (D i).det) hn hs
  · intro K _ m c D hm hn hs
    have h := dual hm (fun i => (D i).det ^ 2) (fun i => pow_ne_zero _ (hn i)) hs
    simpa only [swap, Finset.prod_pow, ← pow_mul, complexDet, show 2 * 2 = (4 : ℕ) by rfl] using h
