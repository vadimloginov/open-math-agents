import OMAStatements.S_mo_388747
import Mathlib

-- Problem: mo-388747
-- Upstream: https://mathoverflow.net/questions/388747
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_388747
open OMA.S_mo_388747
open Matrix

theorem dim_zero (K : Type) [Field K] (V : ℕ → Type)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] [∀ k, FiniteDimensional K (V k)]
    (d : (k : ℕ) → V (k + 1) →ₗ[K] V k) :
    bettiNum K V d 0 + Module.finrank K (LinearMap.range (d 0)) =
      Module.finrank K (V 0) := by
  exact Submodule.finrank_quotient_add_finrank _

theorem dim_succ (K : Type) [Field K] (V : ℕ → Type)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] [∀ k, FiniteDimensional K (V k)]
    (d : (k : ℕ) → V (k + 1) →ₗ[K] V k)
    (hd : ∀ k, (d k).comp (d (k + 1)) = 0) (k : ℕ) :
    bettiNum K V d (k + 1) + Module.finrank K (LinearMap.range (d k)) +
      Module.finrank K (LinearMap.range (d (k + 1))) = Module.finrank K (V (k+1)) := by
  have h := LinearMap.range_le_ker_iff.mpr (hd k)
  have h₁ := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (d (k + 1))).comap (LinearMap.ker (d k)).subtype)
  rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe h)] at h₁
  have h₂ := (d k).finrank_range_add_finrank_ker
  rw [bettiNum]
  omega

theorem alt_identity (c b r : ℕ → ℕ) (h₀ : b 0 + r 0 = c 0)
    (hs : ∀ k, b (k+1) + r k + r (k+1) = c (k+1)) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (c k : ℤ)) -
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (b k : ℤ)) = (r m : ℤ) := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [Finset.sum_range_succ (fun k => (-1 : ℤ) ^ (m+1-k) * (c k : ℤ)) (m+1),
      Finset.sum_range_succ (fun k => (-1 : ℤ) ^ (m+1-k) * (b k : ℤ)) (m+1)]
    have hh (v : ℕ → ℕ) :
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m+1-k) * (v k : ℤ)) =
        -(∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m-k) * (v k : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show m+1-k = (m-k)+1 by omega, pow_succ]
      ring
    rw [hh c, hh b]
    simp only [Nat.sub_self, pow_zero, one_mul]
    have := hs m
    omega

theorem alt_euler (c b r : ℕ → ℕ) (h₀ : b 0 + r 0 = c 0)
    (hs : ∀ k, b (k+1) + r k + r (k+1) = c (k+1)) (N : ℕ)
    (hr : r N = 0) :
    (∑ k ∈ Finset.range (N+1), (-1 : ℤ)^k * (c k : ℤ)) =
    (∑ k ∈ Finset.range (N+1), (-1 : ℤ)^k * (b k : ℤ)) := by
  have h := alt_identity c b r h₀ hs N
  rw [hr, Nat.cast_zero, sub_eq_zero] at h
  have hh (v : ℕ → ℕ) :
      (-1 : ℤ)^N * (∑ k ∈ Finset.range (N+1), (-1 : ℤ)^(N-k) * (v k : ℤ)) =
      ∑ k ∈ Finset.range (N+1), (-1 : ℤ)^k * (v k : ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have he : N + (N-k) = k + (N-k)*2 := by omega
    rw [← mul_assoc, ← pow_add, he, pow_add, Nat.mul_comm (N-k) 2, pow_mul]
    simp
  rw [← hh c, ← hh b, h]

theorem rank_form (F : Type) [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    matRankOver F A = (A.map (Int.cast : ℤ → F)).rank := by
  rfl

theorem minor_exists (F : Type) [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    ∃ (r : Fin A.rank → Fin m) (c : Fin A.rank → Fin n),
      (A.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨I, a, ha, hsp, hli⟩ := exists_linearIndependent' F A.col
  let : Finite I := Finite.of_injective a ha
  let : Fintype I := Fintype.ofFinite I
  have hc : Fintype.card I = A.rank := by
    rw [A.rank_eq_finrank_span_cols, ← hsp]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  let e : Fin A.rank ≃ I := Fintype.equivOfCardEq (by simp [hc])
  let c : Fin A.rank → Fin n := a ∘ e
  let B := A.submatrix id c
  have hB : B.rank = A.rank := by
    rw [← Matrix.rank_transpose]
    have hh : LinearIndependent F Bᵀ.row := hli.comp e e.injective
    simpa using hh.rank_matrix
  obtain ⟨J, b, hb, hsp', hli'⟩ := exists_linearIndependent' F B.row
  let : Finite J := Finite.of_injective b hb
  let : Fintype J := Fintype.ofFinite J
  have hr : Fintype.card J = A.rank := by
    rw [← hB, B.rank_eq_finrank_span_row, ← hsp']
    exact linearIndependent_iff_card_eq_finrank_span.mp hli'
  let e' : Fin A.rank ≃ J := Fintype.equivOfCardEq (by simp [hr])
  refine ⟨b ∘ e', c, ?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  exact hli'.comp e' e'.injective

theorem rank_compare (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    matRankOver (ZMod p) A ≤ matRankOver ℚ A := by
  rw [rank_form, rank_form]
  obtain ⟨r, c, h⟩ := minor_exists (ZMod p) (A.map (Int.cast : ℤ → ZMod p))
  let M := A.submatrix r c
  have hM : M.det ≠ 0 := by
    intro hz
    apply h
    change ((Int.castRingHom (ZMod p)).mapMatrix M).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  have hQ : (((A.map (Int.cast : ℤ → ℚ)).submatrix r c).det) ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    change (M.det : ℚ) ≠ 0
    exact_mod_cast hM
  have hle := Matrix.rank_submatrix_le (A.map (Int.cast : ℤ → ℚ)) r c
  rw [Matrix.rank_of_det_ne_zero hQ, Fintype.card_fin] at hle
  exact hle

theorem cast_complex (F : Type) [Field F] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k+1))) ℤ)
    (hd : ∀ k, d k * d (k+1) = 0) :
    ∀ k, (Matrix.toLin' ((d k).map (Int.cast : ℤ → F))).comp
      (Matrix.toLin' ((d (k+1)).map (Int.cast : ℤ → F))) = 0 := by
  intro k
  rw [← Matrix.toLin'_mul]
  change Matrix.toLin' ((d k).map (Int.castRingHom F) *
    (d (k+1)).map (Int.castRingHom F)) = 0
  rw [← Matrix.map_mul, hd, Matrix.map_zero _ (map_zero _), map_zero]

theorem over_zero (F : Type) [Field F] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k+1))) ℤ) :
    bettiOver F c d 0 + matRankOver F (d 0) = c 0 := by
  simpa [bettiOver, matRankOver, Module.finrank_fintype_fun_eq_card] using
    dim_zero F (fun n => Fin (c n) → F)
      (fun n => Matrix.toLin' ((d n).map (Int.cast : ℤ → F)))

theorem over_succ (F : Type) [Field F] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k+1))) ℤ)
    (hd : ∀ k, d k * d (k+1) = 0) (k : ℕ) :
    bettiOver F c d (k+1) + matRankOver F (d k) + matRankOver F (d (k+1)) =
      c (k+1) := by
  simpa [bettiOver, matRankOver, Module.finrank_fintype_fun_eq_card] using
    dim_succ F (fun n => Fin (c n) → F)
      (fun n => Matrix.toLin' ((d n).map (Int.cast : ℤ → F))) (cast_complex F c d hd) k

theorem rank_over_zero (F : Type) [Field F] {m n : ℕ} :
    matRankOver F (0 : Matrix (Fin m) (Fin n) ℤ) = 0 := by
  rw [rank_form, Matrix.map_zero _ (Int.cast_zero), Matrix.rank_zero]

theorem rank_nonzero_entry (F : Type) [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) (h : A i j ≠ 0) :
    1 ≤ A.rank := by
  let B := A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hB : B.det ≠ 0 := by simpa [B, Matrix.det_fin_one] using h
  have hh := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  change B.rank ≤ A.rank at hh
  rw [Matrix.rank_of_det_ne_zero hB, Fintype.card_fin] at hh
  exact hh

theorem rank_one_column (F : Type) [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) F) (i : Fin m) (h : A i 0 ≠ 0) :
    A.rank = 1 :=
  le_antisymm A.rank_le_width (rank_nonzero_entry F A i 0 h)

theorem rank_one_row (F : Type) [Field F] {n : ℕ}
    (A : Matrix (Fin 1) (Fin n) F) (j : Fin n) (h : A 0 j ≠ 0) :
    A.rank = 1 :=
  le_antisymm A.rank_le_height (rank_nonzero_entry F A 0 j h)

theorem klein_chain : ∀ k, kleinDiff k * kleinDiff (k+1) = 0 := by
  intro k
  rcases k with _ | _ | k <;> simp [kleinDiff]

theorem lens_chain : ∀ k, lens5Diff k * lens5Diff (k+1) = 0 := by
  intro k
  rcases k with _ | _ | k <;> simp [lens5Diff]

theorem mixed_chain : ∀ k, mixedDiff k * mixedDiff (k+1) = 0 := by
  intro k
  rcases k with _ | _ | _ | k
  · simp [mixedDiff]
  · ext i j
    change ((mixedDiff 1) * (mixedDiff 2)) i j = 0
    rw [Matrix.mul_apply]
    change (∑ x : Fin 2, mixedDiff 1 i x * mixedDiff 2 x j) = 0
    rw [Fin.sum_univ_two]
    change (2 : ℤ) * 0 + 0 * 3 = 0
    norm_num
  · simp [mixedDiff]
  · simp [mixedDiff]

theorem klein_rank (F : Type) [Field F] [DecidableEq F] :
    matRankOver F (kleinDiff 1) = if (2 : F) = 0 then 0 else 1 := by
  classical
  rw [rank_form]
  split
  next h =>
    have hz : (kleinDiff 1).map (Int.cast : ℤ → F) = 0 := by
      ext i j
      simp [kleinDiff, apply_ite, h]
    rw [hz, Matrix.rank_zero]
  next h =>
    apply rank_one_column F _ (0 : Fin 2)
    change ((2 : ℤ) : F) ≠ 0
    simpa using h

theorem lens_rank (F : Type) [Field F] [DecidableEq F] :
    matRankOver F (lens5Diff 1) = if (5 : F) = 0 then 0 else 1 := by
  classical
  rw [rank_form]
  split
  next h =>
    have hz : (lens5Diff 1).map (Int.cast : ℤ → F) = 0 := by
      ext i j
      simp [lens5Diff, h]
    rw [hz, Matrix.rank_zero]
  next h =>
    apply rank_one_column F _ (0 : Fin 1)
    change ((5 : ℤ) : F) ≠ 0
    simpa using h

theorem mixed_rank_one (F : Type) [Field F] [DecidableEq F] :
    matRankOver F (mixedDiff 1) = if (2 : F) = 0 then 0 else 1 := by
  classical
  rw [rank_form]
  split
  next h =>
    have hz : (mixedDiff 1).map (Int.cast : ℤ → F) = 0 := by
      ext i j
      simp [mixedDiff, apply_ite, h]
    rw [hz, Matrix.rank_zero]
  next h =>
    apply rank_one_row F _ (0 : Fin 2)
    change ((2 : ℤ) : F) ≠ 0
    simpa using h

theorem mixed_rank_two (F : Type) [Field F] [DecidableEq F] :
    matRankOver F (mixedDiff 2) = if (3 : F) = 0 then 0 else 1 := by
  classical
  rw [rank_form]
  split
  next h =>
    have hz : (mixedDiff 2).map (Int.cast : ℤ → F) = 0 := by
      ext i j
      simp [mixedDiff, apply_ite, h]
    rw [hz, Matrix.rank_zero]
  next h =>
    apply rank_one_column F _ (1 : Fin 2)
    change ((3 : ℤ) : F) ≠ 0
    simpa using h

end OMA.Aux_mo_388747

open OMA.S_mo_388747 OMA.Aux_mo_388747 in
theorem OMA.solution : type_of% @OMA.S_mo_388747.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V _ _ _ d hd
    have h₀ := dim_zero K V d
    have hs := dim_succ K V d hd
    refine ⟨?_, alt_identity _ _ _ h₀ hs, ?_⟩
    · intro k
      cases k with
      | zero => omega
      | succ k =>
        have := hs k
        omega
    · intro N hN
      apply alt_euler _ _ (fun k => Module.finrank K (LinearMap.range (d k))) h₀ hs N
      rw [hN, LinearMap.range_zero, finrank_bot]
  · intro p _ c d hd
    have hr : ∀ k, matRankOver (ZMod p) (d k) ≤ matRankOver ℚ (d k) :=
      fun k => rank_compare p (d k)
    have hQ₀ := over_zero ℚ c d
    have hP₀ := over_zero (ZMod p) c d
    have hQs := over_succ ℚ c d hd
    have hPs := over_succ (ZMod p) c d hd
    refine ⟨hr, ?_, ?_⟩
    · intro k
      cases k with
      | zero =>
        have := hr 0
        omega
      | succ k =>
        have := hr k
        have := hr (k+1)
        have := hQs k
        have := hPs k
        omega
    · intro m
      have hQ := alt_identity c (bettiOver ℚ c d) (fun k => matRankOver ℚ (d k)) hQ₀ hQs m
      have hP := alt_identity c (bettiOver (ZMod p) c d)
        (fun k => matRankOver (ZMod p) (d k)) hP₀ hPs m
      have := hr m
      omega
  · have hk (F : Type) [Field F] [DecidableEq F] :
        bettiOver F kleinRanks kleinDiff 1 + (if (2 : F) = 0 then 0 else 1) = 2 := by
      have h := over_succ F kleinRanks kleinDiff klein_chain 0
      have hz : matRankOver F (kleinDiff 0) = 0 := rank_over_zero F
      rw [hz, klein_rank] at h
      simpa [kleinRanks] using h
    have hl (F : Type) [Field F] [DecidableEq F] :
        bettiOver F lens5Ranks lens5Diff 1 + (if (5 : F) = 0 then 0 else 1) = 1 := by
      have h := over_succ F lens5Ranks lens5Diff lens_chain 0
      have hz : matRankOver F (lens5Diff 0) = 0 := rank_over_zero F
      rw [hz, lens_rank] at h
      simpa [lens5Ranks] using h
    refine ⟨klein_chain, ?_, ?_, ?_, lens_chain, ?_, ?_, ?_⟩
    · have h := hk ℚ
      norm_num at h
      omega
    · have h := hk (ZMod 2)
      have hz : (2 : ZMod 2) = 0 := by decide
      simp [hz] at h
      exact h
    · intro _
      have h := hk (ZMod 5)
      have hz : (2 : ZMod 5) ≠ 0 := by
        exact (ZMod.natCast_eq_zero_iff 2 5).not.mpr (by decide)
      simp [hz] at h
      omega
    · have h := hl ℚ
      norm_num at h
      exact h
    · have h := hl (ZMod 2)
      have hz : (5 : ZMod 2) ≠ 0 := by decide
      simp [hz] at h
      exact h
    · intro _
      have h := hl (ZMod 5)
      have hz : (5 : ZMod 5) = 0 := by
        exact (ZMod.natCast_eq_zero_iff 5 5).mpr (dvd_refl 5)
      simp [hz] at h
      exact h
  · refine ⟨?_, mixed_chain, ?_, ?_⟩
    · intro p q _ _ c d hd k
      have h := over_succ ℚ c d hd k
      unfold torsRank
      omega
    · intro p _
      have h := over_succ (ZMod p) mixedRanks mixedDiff mixed_chain 1
      rw [mixed_rank_one, mixed_rank_two] at h
      change bettiOver (ZMod p) mixedRanks mixedDiff 2 +
        (if (2 : ZMod p) = 0 then 0 else 1) +
        (if (3 : ZMod p) = 0 then 0 else 1) = 2 at h
      by_cases h2 : (2 : ZMod p) = 0 <;> by_cases h3 : (3 : ZMod p) = 0
      · have hh : (1 : ZMod p) = 0 := by linear_combination h3 - h2
        exact (one_ne_zero hh).elim
      all_goals (simp [h2, h3] at h; omega)
    · have h := over_succ ℚ mixedRanks mixedDiff mixed_chain 1
      rw [mixed_rank_one, mixed_rank_two] at h
      norm_num [mixedRanks] at h
      have h2 : (2 : ZMod 2) = 0 := by decide
      have h3 : (3 : ZMod 3) = 0 := by decide
      unfold torsRank
      rw [mixed_rank_one, mixed_rank_two, mixed_rank_one, mixed_rank_two]
      simp [h2, h3]
      omega
