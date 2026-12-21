import OMAStatements.S_mo_453654
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
-- ID: mo-453654
-- UTC: 2026-12-21T07:59:30Z
-- SHA: dee69f772113c8d0507d358c28d2497c425df624
-- Model: GPT-6

open CategoryTheory OMA.S_mo_453654

theorem OMA.solution : type_of% @OMA.S_mo_453654.main := by
  classical
  suffices localResult : ∀ (𝕜 : Type _) [RCLike 𝕜] (E F : Type _) [NormedAddCommGroup E]
      [NormedAddCommGroup F] [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
      (x : ℕ → E) (a b : F), Reindex (𝕜 := 𝕜) x → ChooseTwo (𝕜 := 𝕜) x a b → a = b by
    refine ⟨localResult, ?_⟩
    intro 𝕜 _ H _ _ D comp X Y f g
    apply ContinuousLinearMap.ext
    intro v
    let Z := TopCat.of (ℕ × X)
    let i : ℕ → (X ⟶ Z) := fun n =>
      TopCat.ofHom ⟨fun z => (n,z), continuous_const.prodMk continuous_id⟩
    apply localResult 𝕜 (H Z) (H Y) (fun n => D (i n) v)
    · intro r
      let p : Z ⟶ Z := TopCat.ofHom (X := ℕ × X) (Y := ℕ × X)
        ⟨fun z => (r z.1,z.2), continuous_prod_of_discrete_left.mpr
          (fun n => (continuous_const (y := r n)).prodMk continuous_id)⟩
      refine ⟨D p, fun n => ?_⟩
      change ((D p).comp (D (i n))) v = _
      rw [← comp]
      rfl
    · intro s
      let k : ℕ → (X ⟶ Y) := fun n => if s n then f else g
      let p : Z ⟶ Y := TopCat.ofHom (X := ℕ × X) (Y := Y)
        ⟨fun z => k z.1 z.2, continuous_prod_of_discrete_left.mpr
          (fun n => (k n).hom.continuous)⟩
      refine ⟨D p, fun n => ?_⟩
      change ((D p).comp (D (i n))) v = _
      rw [← comp]
      change D (k n) v = _
      simp only [k]
      split <;> rfl
  intro 𝕜 _ E F _ _ _ _ x a b reindex chooseTwo
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C := by
    by_contra! h
    choose r hr using fun n => h ((n : ℕ) * ‖x n‖)
    obtain ⟨T,hT⟩ := reindex r
    obtain ⟨n,hn⟩ := exists_nat_gt ‖T‖
    have ht := T.le_opNorm (x n)
    rw [hT] at ht
    exact (hr n).not_ge (ht.trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))
  let y : ℕ → E := Nat.rec 0 fun n z =>
    if ‖z + x n‖ ^ 2 ≤ ‖z‖ ^ 2 + ‖x n‖ ^ 2 then z + x n else z - x n
  let s : ℕ → Bool := fun n => decide (‖y n + x n‖ ^ 2 ≤ ‖y n‖ ^ 2 + ‖x n‖ ^ 2)
  have step (n : ℕ) : y (n+1) = if s n then y n + x n else y n - x n := by
    simp only [s, decide_eq_true_eq]
    rfl
  have bound (n : ℕ) : ‖y n‖ ^ 2 ≤ n * C ^ 2 := by
    induction n with
    | zero => simp [show y 0 = 0 from rfl]
    | succ n ih =>
      have hx := pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
      have hp := parallelogram_law_with_norm 𝕜 (y n) (x n)
      rw [step, Nat.cast_succ]
      simp only [s, decide_eq_true_eq]
      split <;> linarith
  obtain ⟨A,hA⟩ := chooseTwo s
  obtain ⟨B,hB⟩ := chooseTwo (fun n => !(s n))
  let T := A - B
  have image (n : ℕ) : T (y n) = n • (a - b) := by
    induction n with
    | zero => simp [show y 0 = 0 from rfl]
    | succ n ih =>
      rw [step, succ_nsmul]
      have ht : T (x n) = if s n then a-b else b-a := by
        simp only [T, sub_apply, hA, hB]
        cases s n <;> rfl
      split
      · rename_i e; rw [map_add, ih, ht, if_pos e]
      · rename_i e; rw [map_sub, ih, ht, if_neg e, sub_eq_add_neg, neg_sub]
  by_contra h
  have pos : 0 < ‖a-b‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  obtain ⟨n,hn⟩ := exists_nat_gt (‖T‖ ^ 2 * C ^ 2 / ‖a-b‖ ^ 2)
  have big := (div_lt_iff₀ pos).mp hn
  have np : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have ht := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (y n)) 2
  rw [image, ← Nat.cast_smul_eq_nsmul 𝕜, norm_smul, RCLike.norm_natCast, mul_pow, mul_pow] at ht
  linarith [mul_lt_mul_of_pos_left big np,
    mul_le_mul_of_nonneg_left (bound n) (sq_nonneg ‖T‖)]
