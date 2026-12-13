import OMAStatements.S_mo_342809
import Mathlib

-- Problem: mo-342809
-- Upstream: https://mathoverflow.net/questions/342809
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_342809

abbrev G := Equiv.Perm (Fin 3)

variable {k W : Type} [Field k] [AddCommGroup W] [Module k W]

lemma average (h : (6 : k) ≠ 0) (f : G → Module.End k W)
    (hf : ∀ a b, f (a * b) = f a * f b) :
    let P := (6 : k)⁻¹ • ∑ a, f a
    P * P = P ∧ (∀ a, P * f a = P) ∧ (∀ a, f a * P = P) := by
  intro P
  have right (a : G) : P * f a = P := by
    unfold P
    rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [← hf]
    exact congrArg ((6 : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulRight a) f)
  refine ⟨?_, right, ?_⟩
  · change P * ((6 : k)⁻¹ • ∑ a, f a) = P
    rw [mul_smul_comm, Finset.mul_sum]
    simp_rw [right]
    have hc : Fintype.card G = 6 := by unfold G; rw [Fintype.card_perm, Fintype.card_fin]; rfl
    rw [Finset.sum_const, Finset.card_univ, hc, ← Nat.cast_smul_eq_nsmul k]
    norm_num only [Nat.cast_ofNat]
    exact inv_smul_smul₀ h P
  · intro a
    unfold P
    rw [mul_smul_comm, Finset.mul_sum]
    simp_rw [← hf]
    exact congrArg ((6 : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft a) f)

lemma splitMix (h : (2 : k) ≠ 0) (M R : Module.End k W)
    (hm : M * M = M) (hr : R * R = 1) (hc : M * R = R * M) :
    let A := (2 : k)⁻¹ • ((1 + R) * M)
    let B := (2 : k)⁻¹ • ((1 - R) * M)
    A + B = M ∧ A * A = A ∧ B * B = B ∧ A * B = 0 ∧ B * A = 0 := by
  intro A B
  have sum : A + B = M := by
    unfold A B
    rw [← smul_add, add_mul, sub_mul, one_mul, add_add_sub_cancel, ← two_smul k]
    exact inv_smul_smul₀ h M
  have ab : A * B = 0 := by
    have c : M * (1 - R) = (1 - R) * M := by rw [mul_sub, sub_mul, mul_one, one_mul, hc]
    have z : (1 + R) * (1 - R) = 0 := by rw [mul_sub, mul_one, add_mul, one_mul, hr, add_comm R, sub_self]
    unfold A B
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc M, c, ← mul_assoc, ← mul_assoc, z, zero_mul, zero_mul, smul_zero, smul_zero]
  have ba : B * A = 0 := by
    have c : M * (1 + R) = (1 + R) * M := by rw [mul_add, add_mul, mul_one, one_mul, hc]
    have z : (1 - R) * (1 + R) = 0 := by rw [mul_add, mul_one, sub_mul, one_mul, hr]; abel
    unfold A B
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc M, c, ← mul_assoc, ← mul_assoc, z, zero_mul, zero_mul, smul_zero, smul_zero]
  refine ⟨sum, ?_, ?_, ab, ba⟩
  · have e : A * M = A := by unfold A; rw [smul_mul_assoc, mul_assoc, hm]
    rwa [← sum, mul_add, ab, add_zero] at e
  · have e : B * M = B := by unfold B; rw [smul_mul_assoc, mul_assoc, hm]
    rwa [← sum, mul_add, ba, zero_add] at e

end OMA.Aux_mo_342809

open OMA.Aux_mo_342809

theorem OMA.solution : type_of% @OMA.S_mo_342809.main := by
  intro k W _ _ _ h ρ S A M s P Q
  have h2 : (2 : k) ≠ 0 := by
    intro e
    apply h
    calc
      (6 : k) = 2 * 3 := by norm_num
      _ = 0 := by rw [e, zero_mul]
  obtain ⟨ss, sr, sl⟩ := average h ρ (map_mul ρ)
  change S * S = S at ss
  change ∀ a, S * ρ a = S at sr
  change ∀ a, ρ a * S = S at sl
  let c : G → k := fun a => ((Equiv.Perm.sign a : ℤ) : k)
  have cc (a : G) : c a * c a = 1 := by
    unfold c
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  obtain ⟨aa, ar, al⟩ := average h (fun a => c a • ρ a) (by
    intro a b
    simp only [c, map_mul, Units.val_mul, Int.cast_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    rw [mul_comm (G := k)])
  change A * A = A at aa
  change ∀ a, A * (c a • ρ a) = A at ar
  change ∀ a, (c a • ρ a) * A = A at al
  have ac (a : G) : A * ρ a = ρ a * A := by
    have e := (ar a).trans (al a).symm
    rw [mul_smul_comm (c a), smul_mul_assoc (c a)] at e
    simpa only [smul_smul, cc, one_smul] using congrArg (c a • ·) e
  have cs : c s = -1 := by
    simp [c, s, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)]
  have vanish (x : Module.End k W) (e : x = -x) : x = 0 := by
    have z : (2 : k) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
    exact (smul_eq_zero.mp z).resolve_left h2
  have sa : S * A = 0 := by
    apply vanish
    calc
      S * A = S * ((c s • ρ s) * A) := by rw [al]
      _ = -(S * A) := by rw [← mul_assoc, mul_smul_comm (c s), sr, cs, neg_one_smul, neg_mul]
  have as' : A * S = 0 := by
    apply vanish
    calc
      A * S = (A * (c s • ρ s)) * S := by rw [ar]
      _ = -(A * S) := by rw [mul_assoc, smul_mul_assoc (c s), sl, cs, neg_one_smul, mul_neg]
  have sm : S * M = 0 := by unfold M; rw [mul_sub, mul_sub, mul_one, ss, sa, sub_self, sub_zero]
  have ms : M * S = 0 := by unfold M; rw [sub_mul, sub_mul, one_mul, ss, as', sub_self, sub_zero]
  have am : A * M = 0 := by unfold M; rw [mul_sub, mul_sub, mul_one, as', sub_zero, aa, sub_self]
  have ma : M * A = 0 := by unfold M; rw [sub_mul, sub_mul, one_mul, sa, sub_zero, aa, sub_self]
  have mm : M * M = M := by
    calc
      M * M = M * (1 - S - A) := rfl
      _ = M := by rw [mul_sub, mul_sub, mul_one, ms, ma, sub_zero, sub_zero]
  have mc (a : G) : M * ρ a = ρ a * M := by
    unfold M
    rw [sub_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one, sr, sl, ac]
  refine ⟨ss, aa, mm, sa, as', sm, ms, am, ma, ?_, mc, splitMix h2 M (ρ s) mm ?_ (mc s)⟩
  · unfold M
    abel
  · rw [← map_mul, show s * s = 1 from Equiv.swap_mul_self _ _, map_one]
