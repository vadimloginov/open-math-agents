import OMAStatements.S_mo_126106
import Mathlib

-- Problem: mo-126106
-- Upstream: https://mathoverflow.net/questions/126106
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_126106
open Polynomial

theorem field_case {K : Type} [Field K] (n : ℕ) (f u v : Fin (n+1) → Matrix (Fin n) (Fin n) K)
    (huv : ∀ i, u i * v i = f i) (hvu : ∀ i, v i * u i = f 0)
    (horth : ∀ i j, i ≠ j → f i * f j = 0) : (1 - f 0).det = 1 := by
  classical
  let F : Fin (n+1) → Matrix (Fin n) (Fin n) K[X] := fun i => (X : K[X]) • (f i).map C
  let P : Fin (n+1) → K[X] := fun i => (1 + F i).det
  have hP : ∀ i, P i = P 0 := by
    intro i
    show (1 + (X : K[X]) • (f i).map C).det = (1 + (X : K[X]) • (f 0).map C).det
    rw [← huv i, ← hvu i, Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul,
      Matrix.det_one_add_mul_comm, Matrix.mul_smul]
  have hprod : ∀ s : Finset (Fin (n+1)), ∏ i ∈ s, P i = (1 + ∑ i ∈ s, F i).det := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, ← Matrix.det_mul, Finset.sum_insert ha]
      congr 1
      have : F a * ∑ i ∈ s, F i = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        show ((X : K[X]) • (f a).map C) * ((X : K[X]) • (f i).map C) = 0
        rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, horth a i hne]; simp
      rw [mul_add, mul_one, add_mul, one_mul, this]; abel
  have hpow : (P 0)^(n+1) = (1 + ∑ i, F i).det := by
    rw [← hprod Finset.univ, Finset.prod_congr rfl (fun i _ => hP i)]; simp
  have hdeg : ((1 + ∑ i, F i).det).natDegree ≤ n := by
    have := natDegree_det_X_add_C_le (∑ i, f i) (1 : Matrix (Fin n) (Fin n) K)
    have e : (X : K[X]) • (∑ i, f i).map C + (1 : Matrix (Fin n) (Fin n) K).map C
        = 1 + ∑ i, F i := by
      rw [add_comm]; congr 1
      · simp
      · ext a b; simp [F, Matrix.sum_apply, Finset.mul_sum]
    rw [e] at this; simpa using this
  have hd0 : (P 0).natDegree = 0 := by
    have := congrArg natDegree hpow
    rw [natDegree_pow] at this
    by_contra h
    have h1 : 1 ≤ (P 0).natDegree := by omega
    nlinarith
  have hev : ∀ r : K, (P 0).eval r = (1 + r • f 0).det := by
    intro r
    show ((1 + (X : K[X]) • (f 0).map C).det).eval r = _
    rw [← coe_evalRingHom, RingHom.map_det]; congr 1; ext a b
    by_cases hab : a = b <;> simp [hab] <;> ring
  have hc := eq_C_of_natDegree_eq_zero hd0
  have h0 := hev 0
  have h1 := hev (-1)
  rw [hc, eval_C] at h0 h1
  rw [zero_smul, add_zero, Matrix.det_one] at h0
  rw [h0] at h1
  rw [show 1 - f 0 = 1 + (-1 : K) • f 0 by simp [sub_eq_add_neg]]
  exact h1.symm

theorem key {R : Type} [CommRing R] (n : ℕ) (f u v : Fin (n+1) → Matrix (Fin n) (Fin n) R)
    (huv : ∀ i, u i * v i = f i) (hvu : ∀ i, v i * u i = f 0)
    (horth : ∀ i j, i ≠ j → f i * f j = 0) (hidem : f 0 * f 0 = f 0) : f 0 = 0 := by
  classical
  have hunit : IsUnit (1 - f 0).det := by
    by_contra hnu
    obtain ⟨m, hm, hmem⟩ :=
      exists_max_ideal_of_mem_nonunits (show (1 - f 0).det ∈ nonunits R from hnu)
    have := hm
    let fld : Field (R ⧸ m) := Ideal.Quotient.field m
    let π := Ideal.Quotient.mk m
    have key1 := field_case n (fun i => (f i).map π) (fun i => (u i).map π) (fun i => (v i).map π)
      (fun i => by
        show (u i).map π * (v i).map π = (f i).map π
        rw [← Matrix.map_mul, huv])
      (fun i => by
        show (v i).map π * (u i).map π = (f 0).map π
        rw [← Matrix.map_mul, hvu])
      (fun i j hij => by
        show (f i).map π * (f j).map π = 0
        rw [← Matrix.map_mul, horth i j hij]; simp)
    have h2 : π ((1 - f 0).det) = 1 := by
      rw [RingHom.map_det, ← key1]; congr 1; ext a b
      by_cases hab : a = b <;> simp [hab]
    have h3 : π ((1 - f 0).det) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [h3] at h2; exact zero_ne_one h2
  have h4 : f 0 * (1 - f 0) = 0 := by rw [mul_sub, mul_one, hidem, sub_self]
  have hinv := Matrix.mul_nonsing_inv (1 - f 0) hunit
  calc f 0 = f 0 * ((1 - f 0) * (1 - f 0)⁻¹) := by rw [hinv, mul_one]
    _ = 0 := by rw [← mul_assoc, h4, zero_mul]

end OMA.Aux_mo_126106

theorem OMA.solution : type_of% @OMA.S_mo_126106.main := by
  intro R _ n φ
  classical
  let e : Fin (n+1) → Fin (n+1) → Matrix (Fin (n+1)) (Fin (n+1)) R :=
    fun i j => Matrix.single i j 1
  have he : ∀ i j k, e i j * e j k = e i k := fun i j k => by
    simp [e, Matrix.single_mul_single_same]
  have hne : ∀ i j k l, j ≠ k → e i j * e k l = 0 := fun i j k l h =>
    Matrix.single_mul_single_of_ne 1 i j k h 1
  have h0 : φ (e 0 0) = 0 :=
    OMA.Aux_mo_126106.key n (fun i => φ (e i i)) (fun i => φ (e i 0)) (fun i => φ (e 0 i))
      (fun i => by
        show φ (e i 0) * φ (e 0 i) = φ (e i i)
        rw [← map_mul, he])
      (fun i => by
        show φ (e 0 i) * φ (e i 0) = φ (e 0 0)
        rw [← map_mul, he])
      (fun i j hij => by
        show φ (e i i) * φ (e j j) = 0
        rw [← map_mul, hne _ _ _ _ hij, map_zero])
      (by
        show φ (e 0 0) * φ (e 0 0) = φ (e 0 0)
        rw [← map_mul, he])
  have hi : ∀ i, φ (e i i) = 0 := by
    intro i
    have : e i i = e i 0 * e 0 0 * e 0 i := by rw [he, he]
    rw [this, map_mul, map_mul, h0]; simp
  have h1 : (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) = ∑ i, e i i := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · simp [e, Matrix.single_apply, Matrix.one_apply]
    · intro i _ hia; simp [e, hia]
    · simp
  apply NonUnitalRingHom.ext
  intro M
  have h2 : M = M * 1 := (mul_one M).symm
  rw [h2, map_mul, h1, map_sum]; simp [hi]
