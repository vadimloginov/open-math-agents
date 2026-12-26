import OMAStatements.S_mo_118393
-- ID: mo-118393
-- UTC: 2026-12-26T10:07:01Z
-- SHA: fe514f2b20abb03b00104fdb4a8df38edee0745a
-- Model: GPT-6
-- A trajectory avoiding all new edges survives corner cuts.
-- Missing: guarantee such a trajectory from existence alone.
open OMA.S_mo_118393
open scoped RealInnerProductSpace

theorem OMA.partial_1 {n : ℕ} (hn : 3 ≤ n) {v : ZMod n → Pl}
    (hv : IsConvexPolygonVertices v) {i j : ZMod n} {x : Pl}
    (hi : OnEdgeInterior v i x) (hj : OnEdgeInterior v j x) : i = j := by
  obtain ⟨s, _, _, hs⟩ := hi
  obtain ⟨t, ht, ht', hxt⟩ := hj
  let f := fun k => cross (v (i+1) - v i) (v k - v i)
  have hz : (1-t) * f j + t * f (j+1) = 0 := by
    calc
      _ = cross (v (i+1) - v i) (x - v i) := by
        rw [hxt]
        simp [f, cross]
        ring
      _ = 0 := by rw [hs]; simp [cross]; ring
  have hnonneg : 0 ≤ f j * f (j+1) := by
    by_cases h : j = i ∨ j = i+1 ∨ j+1 = i ∨ j+1 = i+1
    · rcases h with h|h|h|h <;> simp [f, h, cross, mul_comm]
    exact ((hv.2 i).2 _ _ (by tauto) (by tauto) (by tauto) (by tauto)).le
  have zero : f j = 0 := by
    by_contra h
    have := mul_pos (sub_pos.mpr ht') (sq_pos_of_ne_zero h)
    nlinarith only [this, mul_nonneg ht.le hnonneg, congrArg (· * f j) hz]
  have zero' : f (j+1) = 0 := by
    rw [zero, mul_zero, zero_add] at hz
    exact (mul_eq_zero.mp hz).resolve_left ht.ne'
  by_contra h
  have a : j = i+1 := by by_contra e; exact (hv.2 i).1 j (Ne.symm h) e zero
  have b : j+1 = i := by
    by_contra e
    exact (hv.2 i).1 _ e (fun he => h (add_right_cancel he).symm) zero'
  have c : (2 : ZMod n) = 0 := by
    apply add_left_cancel (a := i)
    rw [← one_add_one_eq_two, ← add_assoc, ← a, b, add_zero]
  have : NeZero n := ⟨by omega⟩
  have := congrArg ZMod.val c
  simp [ZMod.val_ofNat, Nat.mod_eq_of_lt (show 2 < n by omega)] at this

theorem OMA.partial_2 {n m r : ℕ} (hn : 3 ≤ n) {v : ZMod n → Pl}
    (hv : IsConvexPolygonVertices v) {w : ZMod m → Pl} {q : ℕ → Pl}
    (hq : IsPeriodicBilliardTrajectory w r q)
    (f : ZMod n → ZMod m)
    (sub : ∀ i x, OnEdgeInterior w (f i) x → OnEdgeInterior v i x)
    (dir : ∀ i, ∃ a : ℝ, a ≠ 0 ∧ w (f i + 1) - w (f i) = a • (v (i+1) - v i))
    (avoid : ∀ j, ∃ i, OnEdgeInterior w (f i) (q j)) :
    IsPeriodicBilliardTrajectory v r q := by
  have back : ∀ j i, OnEdgeInterior v i (q j) → OnEdgeInterior w (f i) (q j) := by
    intro j i hi
    obtain ⟨k, hk⟩ := avoid j
    rw [OMA.partial_1 hn hv hi (sub k _ hk)]
    exact hk
  refine ⟨hq.hm, hq.periodic, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := avoid j
    exact ⟨i, sub i _ hi⟩
  · intro j i h h'
    exact hq.noSameEdge j (f i) (back j i h) (back _ i h')
  · intro j i h
    obtain ⟨a, ha, he⟩ := dir i
    have scale (d u : Pl) : reflectAcross (a • d) u = reflectAcross d u := by
      unfold reflectAcross
      rw [real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, smul_smul]
      congr 2
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
      field_simp
    simpa only [he, scale] using hq.reflection j (f i) (back _ i h)

