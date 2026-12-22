import OMAStatements.S_mo_370969

-- ID: mo-370969
-- UTC: 2026-12-22T22:57:04Z
-- SHA: cf087fdea7471325deba2b4c0d7c159cf8389561
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_370969.main := by
  intro p hp K _ _ L _ _ _ n a b
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  let A := Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ))
  let B := (algebraMap K L).mapMatrix A
  let c := fun i : Fin n => algebraMap K L (b i) ^ p ^ (n - 1 - (i : ℕ))
  let e := (Equiv.refl (Fin n)).arrowCongr (iterateFrobeniusEquiv L p (n - 1)).toEquiv
  trans ∃! y, B.mulVec y = c
  · apply e.existsUnique_congr
    intro x
    rw [funext_iff]
    apply forall_congr'
    intro i
    rw [← (iterateFrobeniusEquiv L p (n - 1 - i.val)).injective.eq_iff, map_sum]
    change (∑ j, iterateFrobeniusEquiv L p (n - 1 - i.val)
      (algebraMap K L (a i j) * x j ^ p ^ i.val)) = _ ↔
      (∑ j, algebraMap K L (a i j ^ p ^ (n - 1 - i.val)) *
        iterateFrobeniusEquiv L p (n - 1) (x j)) = _
    have h : p ^ (n - 1 - i.val) * p ^ i.val = p ^ (n - 1) := by
      rw [mul_comm, ← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n - 1)]
    simp only [map_mul, iterateFrobeniusEquiv_def, map_pow, c]
    simp only [← pow_mul, h]
  have hu : IsUnit B ↔ A.det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change ((algebraMap K L).mapMatrix A).det ≠ 0 ↔ _
    rw [← RingHom.map_det, map_ne_zero_iff _ (algebraMap K L).injective]
  rw [← hu]
  constructor
  · rintro ⟨x, hx, uniq⟩
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro y z hyz
    have hz := uniq (x + (y - z)) (by dsimp only; rw [Matrix.mulVec_add, Matrix.mulVec_sub, hyz,
      sub_self, add_zero, hx])
    exact sub_eq_zero.mp (add_left_cancel (hz.trans (add_zero x).symm))
  · intro h
    obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h c
    exact ⟨x, hx, fun y hy => Matrix.mulVec_injective_iff_isUnit.mpr h (hy.trans hx.symm)⟩
