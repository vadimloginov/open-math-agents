import Mathlib

-- ID: mo-251504
-- UTC: 2026-12-25T09:15:02Z
-- Source: bcec9c752b1e8fec21b2580e927273ce0b852808
-- Model: GPT-6
-- This rules out short sums of products, including the two-quadric
-- construction in the discussion. An arbitrary containing equation
-- need not come with such a decomposition.
open MvPolynomial

theorem OMA.partial_1 {N r : ℕ} (hr : 2 * r < N)
    (A B : Fin r → MvPolynomial (Fin N) ℂ)
    (ha : ∀ i, eval 0 (A i) = 0) (hb : ∀ i, eval 0 (B i) = 0) :
    ∃ x : Fin N → ℂ, x ≠ 0 ∧
      ∀ j, eval x (pderiv j (∑ i, A i * B i)) = 0 := by
  classical
  let S := Finset.univ.image A ∪ Finset.univ.image B
  let I := Ideal.span (↑S : Set (MvPolynomial (Fin N) ℂ))
  by_contra! h
  have hz : zeroLocus ℂ I = {0} := by
    unfold I
    rw [zeroLocus_span]
    ext x
    simp only [Set.mem_ofPred_eq, aeval_eq_eval, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hn
      obtain ⟨j,hj⟩ := h x hn
      apply hj
      rw [map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      have a := hx (A i) (by simp [S])
      have b := hx (B i) (by simp [S])
      simp [a, b]
    · rintro rfl p hp
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hp
      rcases hp with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
      · exact ha i
      · exact hb i
  let M := vanishingIdeal ℂ ({0} : Set (Fin N → ℂ))
  have hm : M ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz,
      Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hu : M.height ≤ (S.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm
  let f (k : ℕ) (i : Fin N) : MvPolynomial (Fin N) ℂ :=
    if i.val < k then 0 else X i
  let P (k : ℕ) := RingHom.ker (bind₁ (f k)).toRingHom
  have pp (k : ℕ) : (P k).IsPrime := RingHom.ker_isPrime _
  have hi (k : ℕ) (hk : k ≤ N) : (k : ℕ∞) ≤ (P k).height := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      refine le_trans (add_le_add_left (ih (by omega)) 1) ?_
      apply Ideal.height_add_one_le_of_lt_of_isPrime
      constructor
      · intro p hp
        change bind₁ (f k) p = 0 at hp
        change bind₁ (f (k+1)) p = 0
        have e : (fun i => bind₁ (f (k+1)) (f k i)) = f (k+1) := by
          funext i
          by_cases t : i.val < k
          · simp [f,t, Nat.lt_succ_of_lt t]
          · simp [f,t]
        simpa only [bind₁_bind₁, e, map_zero] using congrArg (bind₁ (f (k+1))) hp
      · intro he
        let i : Fin N := ⟨k,hk⟩
        have h1 : X i ∈ P (k+1) := by
          change bind₁ (f (k+1)) (X i) = 0
          simp [f,i]
        have h2 : bind₁ (f k) (X i) = 0 := he h1
        simp [f,i] at h2
  have inc : P N ≤ M := by
    intro p hp
    change bind₁ (f N) p = 0 at hp
    rw [mem_vanishingIdeal_singleton_iff]
    have e : (aeval (R := ℂ) (0 : Fin N → ℂ)).comp (bind₁ (f N)) =
        aeval (R := ℂ) (0 : Fin N → ℂ) := by
      ext i
      simp [f]
    rw [← e, AlgHom.comp_apply, hp, map_zero]
  have low := (hi N le_rfl).trans ((Ideal.height_mono inc).trans hu)
  have hc : S.card ≤ 2 * r := by
    unfold S
    refine (Finset.card_union_le _ _).trans ?_
    simpa [two_mul] using Nat.add_le_add (Finset.card_image_le (s := Finset.univ) (f := A))
      (Finset.card_image_le (s := Finset.univ) (f := B))
  exact (not_le_of_gt hr) ((Nat.cast_le.mp low).trans hc)
