import OMAStatements.S_mo_384481
import Mathlib

-- Problem: mo-384481
-- Upstream: https://mathoverflow.net/questions/384481
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_384481
open Polynomial OMA.S_mo_384481
variable {k : Type} [Field k] {n : ℕ}

lemma pos (p : Polynomial k) (d : ℤ)
    (h : (toLaurent (X * p)).coeff d ≠ 0) : 0 < d := by
  replace h := Finsupp.mem_support_iff.mpr h
  rw [LaurentPolynomial.support_coeff_toLaurent] at h
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp h
  change (0 : ℤ) < (m : ℤ)
  have : m ≠ 0 := by
    rintro rfl
    simp [Polynomial.mem_support_iff] at hm
  omega

variable (U L D : Matrix (Fin n) (Fin n) (LaurentPolynomial k))

lemma splitMul (i j : Fin n) (d : ℤ) (h : ((U * L) i j).coeff d ≠ 0) :
    ∃ a x y, (U i a).coeff x ≠ 0 ∧ (L a j).coeff y ≠ 0 ∧ x + y = d := by
  rw [Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨x, hx, y, hy, he⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset (U i a) (L a j)
      (Finsupp.mem_support_iff.mpr ha))
  exact ⟨a, x, y, Finsupp.mem_support_iff.mp hx, Finsupp.mem_support_iff.mp hy, he⟩

lemma impossible (hu : U ≠ 0)
    (hl : ∀ i j d, (L i j).coeff d ≠ 0 → 0 < d)
    (hd : ∀ i j d, (D i j).coeff d ≠ 0 → d < 0)
    (eq : L * U + U * D = U) : False := by
  let s := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (U i j).coeff.support
  have mem (d : ℤ) : d ∈ s ↔ ∃ i j, (U i j).coeff d ≠ 0 := by
    simp [s, Finsupp.mem_support_iff]
  have hs : s.Nonempty := by
    by_contra hn
    apply hu
    apply Matrix.ext
    intro i j
    apply LaurentPolynomial.ext
    intro d
    by_contra h
    apply hn
    exact ⟨d, (mem d).mpr ⟨i, j, by simpa using h⟩⟩
  let m := s.min' hs
  let M := s.max' hs
  have low (r : ℕ) : ∀ i j d, d ≤ m →
      ((U * D ^ r) i j).coeff d = (U i j).coeff d := by
    induction r with
    | zero => simp
    | succ r ih =>
      intro i j d hdm
      have e := congrArg (fun W => W * D ^ r) eq
      rw [add_mul, mul_assoc, mul_assoc, ← pow_succ'] at e
      have z : ((L * (U * D ^ r)) i j).coeff d = 0 := by
        by_contra h
        obtain ⟨a, x, y, hx, hy, he⟩ := splitMul _ _ i j d h
        have := hl i a x hx
        rw [ih a j y (by omega)] at hy
        have : m ≤ y := Finset.min'_le s y ((mem y).mpr ⟨a, j, hy⟩)
        omega
      have f := congrArg (fun W => (W i j).coeff d) e
      simpa only [Matrix.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        z, zero_add, ih i j d hdm] using f
  have high (r : ℕ) : ∀ i j d, ((U * D ^ r) i j).coeff d ≠ 0 → d + r ≤ M := by
    induction r with
    | zero =>
      intro i j d h
      simp only [pow_zero, mul_one] at h
      simpa using (show d ≤ M from Finset.le_max' s d ((mem d).mpr ⟨i, j, h⟩))
    | succ r ih =>
      intro i j d h
      rw [pow_succ, ← mul_assoc] at h
      obtain ⟨a, x, y, hx, hy, he⟩ := splitMul _ _ i j d h
      have := hd a j y hy
      have := ih i a x hx
      omega
  obtain ⟨i, j, hij⟩ := (mem m).mp (Finset.min'_mem s hs)
  let r := (M - m).toNat + 1
  rw [← low r i j m le_rfl] at hij
  have := high r i j m hij
  omega

end OMA.Aux_mo_384481

open Polynomial OMA.S_mo_384481 OMA.Aux_mo_384481

theorem OMA.solution : type_of% @OMA.S_mo_384481.main := by
  intro k _ n _ A B R _ _ _ C
  rintro ⟨a, b, h⟩
  have e := congrArg (fun x => C.mR x * C.U) h
  rw [map_add, add_mul, C.glueLeft, C.glueRight, map_one, one_mul,
    map_mul C.mA, map_mul C.mB, C.coordA, C.coordB, Matrix.smul_mul, Matrix.smul_mul,
    one_mul, one_mul] at e
  refine impossible _ _ _ ?_ ?_ ?_ e
  · intro hz
    have := C.inv
    rw [hz, zero_mul] at this
    exact zero_ne_one this
  · intro i j d hd
    exact pos (C.mA a i j) d hd
  · intro i j d hd
    change (LaurentPolynomial.invert (toLaurent (X * C.mB b i j))).coeff d ≠ 0 at hd
    rw [LaurentPolynomial.invert_apply] at hd
    have := pos _ _ hd
    omega
