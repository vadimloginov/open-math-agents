import OMAStatements.S_arxiv_2101_05338
import Mathlib

-- ID: arxiv-2101.05338
-- UTC: 2026-12-24T13:54:54Z
-- SHA: 845ae01a91043401949c97f8d2c7ced0baeba11e
-- Model: GPT-6

open OMA.S_arxiv_2101_05338

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_05338.main := by
  classical
  intro k A d hs hn ho
  let L := fun (x : Fin k → ℚ) (i : Fin k) => ∑ j, A i j * x j
  -- Apply negative definiteness to the positive part of x - y.
  have cmp (x y : Fin k → ℚ) (h : ∀ i, y i < x i → L y i ≤ L x i) :
      ∀ i, x i ≤ y i := by
    let v : Fin k → ℚ := fun i => max (x i - y i) 0
    intro t
    by_contra! ht
    have hv : v ≠ 0 := by
      intro e
      have et : v t = 0 := congrFun e t
      exact (lt_of_lt_of_le (sub_pos.mpr ht) (le_max_left _ _)).ne et.symm
    apply (hn v hv).not_ge
    apply Finset.sum_nonneg
    intro i _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    by_cases hi : y i < x i
    · apply mul_nonneg (le_max_right _ _)
      refine le_trans (sub_nonneg.mpr (h i hi)) ?_
      unfold L
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub]
      by_cases hij : i = j
      · subst j
        simp [v, max_eq_left (sub_nonneg.mpr hi.le)]
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (ho i j hij)
    · have hz : v i = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))
      simp [hz]
  -- Solve the equations on any chosen set of indices, with zero boundary data.
  have solveOn (s : Finset (Fin k)) (f : Fin k → ℚ) :
      ∃ x, (∀ i ∈ s, L x i = f i) ∧ (∀ i ∉ s, x i = 0) := by
    let T : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
      { toFun := fun x i => if i ∈ s then L x i else x i
        map_add' := by
          intro x y
          funext i
          by_cases hi : i ∈ s <;> simp [hi, L, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c x
          funext i
          by_cases hi : i ∈ s <;> simp [hi, L, Finset.mul_sum, mul_left_comm] }
    have mono (x y) (e : T x = T y) : ∀ i, x i ≤ y i := by
      apply cmp
      intro i hi
      have ei := congrFun e i
      by_cases h : i ∈ s
      · exact le_of_eq (by simpa [T, h] using ei.symm)
      · exact (hi.ne (by simpa [T, h] using ei.symm)).elim
    have inj : Function.Injective T := by
      intro x y e
      exact funext fun i => le_antisymm (mono x y e i) (mono y x e.symm i)
    obtain ⟨x, ex⟩ := LinearMap.surjective_of_injective inj (fun i => if i ∈ s then f i else 0)
    refine ⟨x, ?_, ?_⟩ <;> intro i hi <;> simpa [T, hi] using congrFun ex i
  have increase (x y) (hx : IsRelZariskiNeg A d x) (hy : IsRelZariskiNeg A d y) :
      ∀ i, x i ≤ y i := by
    apply cmp
    intro i hi
    exact (sub_nonneg.mp (hy.2.1 i)).trans (sub_eq_zero.mp
      (hx.2.2 i ((hy.1 i).trans_lt hi))).le
  constructor
  · let good := fun s : Finset (Fin k) => ∃ x : Fin k → ℚ,
        (∀ i, 0 ≤ x i) ∧ (∀ i ∈ s, L x i = d i) ∧ (∀ i ∉ s, x i = 0)
    have he : good ∅ := by exact ⟨0, by simp⟩
    obtain ⟨s, hs', hmax⟩ := Finset.exists_max_image (Finset.univ.filter good)
      Finset.card ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    obtain ⟨x, hx, ex, zx⟩ := (Finset.mem_filter.mp hs').2
    have feasible : ∀ i, L x i ≤ d i := by
      intro i
      by_contra! hi
      have hni : i ∉ s := fun h => hi.ne (ex i h).symm
      obtain ⟨y, ey, zy⟩ := solveOn (insert i s) d
      have hxy : ∀ j, x j ≤ y j := by
        apply cmp
        intro j hj
        by_cases hj' : j ∈ insert i s
        · rw [ey j hj']
          rcases Finset.mem_insert.mp hj' with rfl | hj''
          · exact hi.le
          · exact (ex j hj'').ge
        · rw [zy j hj', zx j (fun h => hj' (Finset.mem_insert_of_mem h))] at hj
          exact (lt_irrefl _ hj).elim
      have hg : good (insert i s) := ⟨y, fun j => (hx j).trans (hxy j), ey, zy⟩
      exact (Finset.card_lt_card (Finset.ssubset_insert hni)).not_ge
        (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))
    have sol : IsRelZariskiNeg A d x := by
      refine ⟨hx, fun i => sub_nonneg.mpr (feasible i), ?_⟩
      intro i hi
      exact sub_eq_zero.mpr (ex i (by by_contra h; exact hi.ne (zx i h).symm)).symm
    refine ⟨x, sol, fun y hy => ?_⟩
    exact funext fun i => le_antisymm (increase y x hy sol i) (increase x y sol hy i)
  · intro a ha
    constructor
    · apply Finset.sum_eq_zero
      intro i _
      rcases (ha.1 i).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [ha.2.2 i h, mul_zero]
    intro b r hb hr hf t
    let s := Finset.univ.filter (fun i => 0 < a i)
    have mem (i) : i ∈ s ↔ 0 < a i := by simp [s]
    have zeroOut (i) (hi : i ∉ s) : a i = 0 :=
      le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (ha.1 i)
    by_cases ht : t ∈ s
    · -- A rational test vector isolates coordinate t by symmetry.
      obtain ⟨w, ew, zw⟩ := solveOn s (fun i => if i = t then -1 else 0)
      have hw : ∀ i, 0 ≤ w i := by
        apply cmp (0 : Fin k → ℚ) w
        intro i hi
        by_cases h : i ∈ s
        · rw [ew i h]
          split <;> simp [L]
        · exact (hi.ne (zw i h)).elim
      let z := fun i => (a i : ℝ) - b i
      have lower : 0 ≤ ∑ i, (w i : ℝ) * (∑ j, (A i j : ℝ) * z j) := by
        apply Finset.sum_nonneg
        intro i _
        by_cases h : i ∈ s
        · apply mul_nonneg (by exact_mod_cast hw i)
          simp only [z, mul_sub, Finset.sum_sub_distrib]
          have e : (d i : ℝ) - ∑ j, (A i j : ℝ) * (a j : ℝ) = 0 := by
            exact_mod_cast ha.2.2 i ((mem i).mp h)
          linarith only [e, hf i, hr i]
        · simp [zw i h]
      have swap : (∑ i, (w i : ℝ) * (∑ j, (A i j : ℝ) * z j)) =
          ∑ j, (L w j : ℝ) * z j := by
        simp only [L, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hs.apply j i]
        ring
      rw [swap] at lower
      have upper : (∑ j, (L w j : ℝ) * z j) ≤ ∑ j : Fin k, if j = t then -z j else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j ∈ s
        · rw [ew j hj]
          split <;> simp
        · have hL : 0 ≤ L w j := by
            apply Finset.sum_nonneg
            intro i _
            by_cases h : j = i
            · subst i
              simp [zw j hj]
            · exact mul_nonneg (ho j i h) (hw i)
          rw [if_neg (show j ≠ t from fun e => hj (e.symm ▸ ht))]
          apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hL)
          simpa [z, zeroOut j hj] using hb j
      have h := lower.trans upper
      simpa [z] using h
    · simpa [zeroOut t ht] using hb t

