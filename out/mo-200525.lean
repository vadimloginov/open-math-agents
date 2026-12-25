import OMAStatements.S_mo_200525
import Mathlib
-- ID: mo-200525
-- UTC: 2026-12-25T12:09:34Z
-- SHA: 2af9aa43b6946428e541d624d8a68fbce99f2a64
-- Model: GPT-6

open OMA.S_mo_200525 MvPolynomial ExteriorAlgebra

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_200525.main := by
  intro K inst
  have dt (r : ℕ) (i : Fin r) : d K r (θ K r i) = algebraMap (P K r) (W K r) (X i) := by
    unfold d θ ExteriorAlgebra.ι
    rw [CliffordAlgebra.contractLeft_ι]
    simp [LinearMap.sum_apply, Pi.single_apply]
  have dm (r : ℕ) (i : Fin r) (z : W K r) :
      d K r (θ K r i * z) = algebraMap (P K r) (W K r) (X i) * z - θ K r i * d K r z := by
    unfold d θ ExteriorAlgebra.ι
    rw [CliffordAlgebra.contractLeft_ι_mul]
    simp [LinearMap.sum_apply, Pi.single_apply, Algebra.smul_def]
  refine ⟨fun r x => CliffordAlgebra.contractLeft_contractLeft _ _, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [dt, Ω, add_sub_cancel_right]
  · let T := θ K 3
    let A := fun i : Fin 3 => algebraMap (P K 3) (W K 3) (X i)
    have swap (i j : Fin 3) : T i * T j = -(T j * T i) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have cyc (i j k : Fin 3) : T i * (T j * T k) = T j * (T k * T i) := by
      rw [← mul_assoc, swap i j, neg_mul, mul_assoc, swap i k, mul_neg, neg_neg]
    have sq (i j : Fin 3) : T i * T j * (T i * T j) = 0 := by
      rw [mul_assoc, ← mul_assoc (T j), swap j i, neg_mul, mul_assoc (T i) (T j)]
      have z : T j * T j = 0 := ExteriorAlgebra.ι_sq_zero _
      rw [z, mul_zero, neg_zero, mul_zero]
    have comm (i : Fin 3) (x : W K 3) : x * A i = A i * x :=
      (Algebra.commutes (X i : P K 3) x).symm
    have ds (i : Fin 3) : d K 3 (A i) = 0 := CliffordAlgebra.contractLeft_algebraMap _ _ _
    have pair (i j k : Fin 3) :
        (A i + T j * T k) * (A i + T j * T k) =
        A i * A i + A i * (T j * T k) + A i * (T j * T k) := by
      rw [add_mul, mul_add, mul_add, sq, comm i (T j * T k), add_zero]
    simp only [Fin.sum_univ_three, Ω]
    change d K 3 (T 0 * T 1 * T 2 - (T 0 * (A 0 + T 1 * T 2) +
      T 1 * (A 1 + T 2 * T 0) + T 2 * (A 2 + T 0 * T 1))) =
      -((A 0 + T 1 * T 2) * (A 0 + T 1 * T 2) +
        (A 1 + T 2 * T 0) * (A 1 + T 2 * T 0) +
        (A 2 + T 0 * T 1) * (A 2 + T 0 * T 1))
    have D (i : Fin 3) (x : W K 3) : d K 3 (T i * x) = A i * x - T i * d K 3 x := dm 3 i x
    have D' (i : Fin 3) : d K 3 (T i) = A i := dt 3 i
    rw [pair, pair, pair, mul_assoc, mul_add, mul_add, mul_add, cyc 1 2 0, cyc 2 0 1]
    simp only [map_sub, map_add, D, D', ds, mul_zero, sub_zero, mul_sub]
    rw [← mul_assoc (T 0) (A 1), comm 1, mul_assoc (A 1), swap 0 2,
      ← mul_assoc (T 0) (T 1), comm 2, mul_neg]
    noncomm_ring
  · intro h
    have e := congrArg (ExteriorAlgebra.algebraMapInv (R := P K 3) (M := Fin 3 → P K 3)) h
    simp [Ω, θ, ExteriorAlgebra.algebraMapInv] at e
    have f := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 0 then (1 : K) else 0)) e
    simp [Fin.sum_univ_three] at f
  · intro v b c h
    rw [map_add, map_add, dm, dt] at h
    unfold d ExteriorAlgebra.ι at h
    rw [CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_algebraMap] at h
    have e := congrArg (CliffordAlgebra.contractLeft
      (Q := (0 : QuadraticForm (P K 2) (Fin 2 → P K 2))) (LinearMap.proj 1)) h
    unfold θ ExteriorAlgebra.ι at e
    simp [CliffordAlgebra.contractLeft_algebraMap_mul, CliffordAlgebra.contractLeft_mul_algebraMap,
      CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_algebraMap] at e
