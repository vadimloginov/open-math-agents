import OMAStatements.S_mo_226227
import Mathlib

-- Problem: mo-226227
-- Upstream: https://mathoverflow.net/questions/226227
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux226227
open Polynomial

theorem poly_id (p : ℕ) (hp : p.Prime) :
    ∃ V : ℤ[X], (1 + X : ℤ[X]) ^ p = 1 + X ^ p + C (p : ℤ) * X * (1 + X * V) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 := hp.two_le
  have h1 : C (p : ℤ) ∣ (1 + X : ℤ[X]) ^ p - 1 - X ^ p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp [hp.ne_zero.symm]
    · by_cases hip : i = p
      · subst hip
        simp [h0.ne']
      · by_cases hlt : i < p
        · have := hp.dvd_choose_self h0.ne' hlt
          simp only [h0.ne', hip, if_false, sub_zero]
          exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp [h0.ne', hip]
  obtain ⟨Q, hQ⟩ := h1
  have c0 : Q.coeff 0 = 0 := by
    have h := congrArg (fun q : ℤ[X] => q.coeff 0) hQ
    simp only [coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow, coeff_C_mul] at h
    simp [hp.ne_zero.symm] at h
    rcases h with h | h
    · exact absurd h hp.ne_zero
    · exact h
  obtain ⟨U, hU⟩ := Polynomial.X_dvd_iff.mpr c0
  have c1 : U.coeff 0 = 1 := by
    have h := congrArg (fun q : ℤ[X] => q.coeff 1) hQ
    simp only [coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow, coeff_C_mul, hU,
      coeff_X_mul] at h
    have e : (1 : ℕ) ≠ p := by omega
    simp [e] at h
    have h' : (p : ℤ) * 1 = p * U.coeff 0 := by simpa using h
    exact (mul_left_cancel₀ hp0 h').symm
  have c2 : (U - 1).coeff 0 = 0 := by simp [c1]
  obtain ⟨V, hV⟩ := Polynomial.X_dvd_iff.mpr c2
  refine ⟨V, ?_⟩
  linear_combination hQ + C (p : ℤ) * hU + C (p : ℤ) * X * hV

theorem core {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (p : ℕ) (hp : 2 ≤ p)
    (D W : R) (hDW : Commute D W) (hid : (p : R) * D * (1 + D * W) = -D ^ p) :
    ∀ n : ℕ, ∀ u : M, D ^ (n + 1) • u = 0 →
      (p ^ ((n + p - 2) / (p - 1))) • (D • u) = 0 := by
  have key : ∀ u : M,
      p • (D • u) = -(D • (D ^ (p - 1) • u)) - p • (D • (D • (W • u))) := by
    intro u
    have h : ((p : R) * D * (1 + D * W)) • u = (-D ^ p) • u := by rw [hid]
    have e : (p : R) * D * (1 + D * W) = (p : R) * D + (p : R) * (D * (D * W)) := by
      noncomm_ring
    have e2 : D ^ p = D * D ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e, add_smul, mul_smul, mul_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul R,
      Nat.cast_smul_eq_nsmul R, neg_smul, e2, mul_smul] at h
    rw [← h]
    abel
  have mono : ∀ (a b : ℕ) (z : M), a ≤ b → p ^ a • z = 0 → p ^ b • z = 0 := by
    intro a b z hab hz
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_comm, mul_smul, hz, smul_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [zero_add, pow_one] at hu
      simp [hu]
    · have hn : n + p - 2 = (n - 1) + (p - 1) := by omega
      rw [hn, Nat.add_div_right _ (by omega : 0 < p - 1)]
      have A : p ^ ((n - 1) / (p - 1)) • (D • (D ^ (p - 1) • u)) = 0 := by
        by_cases hnp : p - 1 ≤ n
        · have h := ih (n - (p - 1)) (by omega) (D ^ (p - 1) • u) (by
            rw [← mul_smul, ← pow_add]
            have : n - (p - 1) + 1 + (p - 1) = n + 1 := by omega
            rw [this, hu])
          have e : n - (p - 1) + p - 2 = n - 1 := by omega
          rw [e] at h
          exact h
        · have e : D * D ^ (p - 1) = D ^ (p - 1 - n) * D ^ (n + 1) := by
            rw [← pow_succ', ← pow_add]
            congr 1
            omega
          rw [← mul_smul, e, mul_smul, hu, smul_zero, smul_zero]
      have B : p ^ ((n - 1) / (p - 1) + 1) • (D • (D • (W • u))) = 0 := by
        have h := ih (n - 1) (by omega) (D • (W • u)) (by
          have e : D ^ (n - 1 + 1) * (D * W) = W * D ^ (n + 1) := by
            rw [← mul_assoc, ← pow_succ, (hDW.pow_left _).eq]
            congr 2
            omega
          rw [← mul_smul, ← mul_smul, mul_assoc, e, mul_smul, hu, smul_zero])
        refine mono _ _ _ ?_ h
        rw [← Nat.add_div_right _ (by omega : 0 < p - 1)]
        apply Nat.div_le_div_right
        omega
      rw [pow_succ, mul_smul, key, smul_sub, smul_neg, A, ← mul_smul,
        ← pow_succ, B]
      simp

theorem vanish_pow {V G : Type} [AddCommGroup V] [AddCommGroup G] (x : V)
    (S : Module.End ℤ (V → G)) (hS : ∀ u y, S u y = u (y + x)) :
    ∀ (n : ℕ) (u : V → G), OMA.S_mo_226227.Vanish n u → ((S - 1) ^ n) u = 0 := by
  intro n
  induction n with
  | zero =>
    intro u h
    funext y
    simpa using h y
  | succ n ih =>
    intro u h
    have h1 := ih _ (h x)
    have e : (S - 1) u = fun y => u (y + x) - u y := by
      funext y
      simp [hS]
    rw [pow_succ, Module.End.mul_apply, e]
    exact h1

theorem shift_pow {V G : Type} [AddCommGroup V] [AddCommGroup G] (x : V)
    (S : Module.End ℤ (V → G)) (hS : ∀ u y, S u y = u (y + x)) :
    ∀ (n : ℕ) (u : V → G) (y : V), (S ^ n) u y = u (y + n • x) := by
  intro n
  induction n with
  | zero => intro u y; simp
  | succ n ih =>
    intro u y
    rw [pow_succ, Module.End.mul_apply, ih, hS, succ_nsmul, add_assoc]

end OMA.Aux226227

theorem OMA.solution : type_of% @OMA.S_mo_226227.main := by
  intro p hp k d G _ f hf x
  have hpp := hp.out
  set S : Module.End ℤ ((Fin k → ZMod p) → G) := LinearMap.funLeft ℤ G (fun y => y + x) with hSdef
  have hS : ∀ u y, S u y = u (y + x) := by
    intro u y
    simp [hSdef, LinearMap.funLeft_apply]
  have hSp : S ^ p = 1 := by
    apply LinearMap.ext
    intro u
    funext y
    rw [OMA.Aux226227.shift_pow x S hS]
    have : p • x = 0 := by
      funext i
      simp
    simp [this]
  obtain ⟨V, hV⟩ := OMA.Aux226227.poly_id p hpp
  have h1 := congrArg (Polynomial.aeval (S - 1)) hV
  simp only [map_pow, map_add, map_one, map_mul, Polynomial.aeval_X, map_natCast,
    add_sub_cancel, hSp] at h1
  have hid : (p : Module.End ℤ ((Fin k → ZMod p) → G)) * (S - 1) *
      (1 + (S - 1) * Polynomial.aeval (S - 1) V) = -(S - 1) ^ p := by
    have e : (p : Module.End ℤ ((Fin k → ZMod p) → G)) * (S - 1) *
      (1 + (S - 1) * Polynomial.aeval (S - 1) V) =
      (1 + (S - 1) ^ p + (p : Module.End ℤ ((Fin k → ZMod p) → G)) * (S - 1) *
      (1 + (S - 1) * Polynomial.aeval (S - 1) V)) - 1 - (S - 1) ^ p := by abel
    rw [e, ← h1]
    abel
  have hc : Commute (S - 1) (Polynomial.aeval (S - 1) V) := by
    have := (Polynomial.commute_X V).map (Polynomial.aeval (S - 1))
    rwa [Polynomial.aeval_X] at this
  have h2 := OMA.Aux226227.core p hpp.two_le (S - 1) _ hc hid d f
    (OMA.Aux226227.vanish_pow x S hS (d + 1) f hf)
  have h3 := congrFun h2 0
  simpa [hS] using h3
