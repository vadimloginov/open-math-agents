import OMAStatements.S_mo_342983
import Mathlib

-- Problem: mo-342983
-- Upstream: https://mathoverflow.net/questions/342983
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_342983.main := by
  intro F _ _
  refine ⟨fun m => Matrix.card_GL_field m, ?_⟩
  let q : ℚ := Fintype.card F
  have hp := Fintype.card_pos (α := F)
  have hq : q ≠ 0 := by unfold q; positivity
  let f := fun i : ℕ => 1 - q ^ (-(i : ℤ))
  let c := fun m : ℕ => (Nat.card (Matrix.GeneralLinearGroup (Fin m) F) : ℚ)
  have prob (m : ℕ) : c m / q ^ (m ^ 2) = ∏ i ∈ Finset.Icc 1 m, f i := by
    have den : q ^ (m ^ 2) = ∏ _ : Fin m, q ^ m := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq, pow_mul]
    unfold c
    rw [Matrix.card_GL_field, Nat.cast_prod, den, ← Finset.prod_div_distrib]
    apply Finset.prod_bij (fun i _ => m - i.val)
    · intro i _
      simp only [Finset.mem_Icc]
      omega
    · intro i _ j _ e
      exact Fin.ext (by omega)
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨⟨m - b, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro i _
      unfold f
      rw [Nat.cast_sub (Nat.pow_le_pow_right hp i.isLt.le), Nat.cast_pow, Nat.cast_pow,
        sub_div, div_self (pow_ne_zero m hq), show -((m - i.val : ℕ) : ℤ) =
          (i.val : ℤ) - m by omega, zpow_sub₀ hq, zpow_natCast, zpow_natCast]
  refine ⟨prob, ?_⟩
  intro n hn
  have shift : (∏ i ∈ Finset.Icc 2 n, (1 - q ^ (1 - (i : ℤ)))) =
      ∏ i ∈ Finset.Icc 1 (n - 1), f i := by
    apply Finset.prod_bij (fun i _ => i - 1)
    · simp only [Finset.mem_Icc]
      intros
      omega
    · simp only [Finset.mem_Icc]
      intros
      omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨b + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      unfold f
      rw [show 1 - (i : ℤ) = -((i - 1 : ℕ) : ℤ) by omega]
  have split : (∏ i ∈ Finset.Icc 1 n, f i) =
      (q - 1) / q * ∏ i ∈ Finset.Icc 2 n, f i := by
    have e : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [e, Finset.prod_insert (by simp)]
    congr 1
    simp [f, sub_div, hq]
  change q ^ (1 - (n : ℤ) ^ 2) / (q - 1) *
    (∏ i ∈ Finset.Icc 2 n, (f i * (1 - q ^ (1 - (i : ℤ))))⁻¹) =
    q ^ ((n - 1) ^ 2) / (c (n - 1) * c n)
  have card (m : ℕ) : c m = (∏ i ∈ Finset.Icc 1 m, f i) * q ^ (m ^ 2) :=
    (div_eq_iff (pow_ne_zero _ hq)).mp (prob m)
  rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, shift, card (n - 1), card n,
    split, zpow_sub₀ hq, zpow_one, ← Nat.cast_pow, zpow_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp
