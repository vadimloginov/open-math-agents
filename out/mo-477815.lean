import OMAStatements.S_mo_477815
import Mathlib
-- ID: mo-477815
-- UTC: 2026-12-22T22:45:30Z
-- SHA: 2a6113aab7bbfdcb8ab50bcc86fd96aef900aca7
-- Model: GPT-6

open OMA.S_mo_477815 Matrix Finset

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_477815.main := by
  classical
  intro n e a ha _ hconn h
  obtain ⟨s, hs, hbal⟩ := h
  cases isEmpty_or_nonempty (Fin n) with
  | inl he => exact ⟨a, ha, isEmptyElim, isEmptyElim⟩
  | inr hn =>
  -- Scale rows by the feasible flow. Subtracting column sums gives a left kernel.
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    ((e i).subVars.count j : ℝ) * s i
  let D := fun j => ∑ i, M i j
  have hm (i j) : 0 ≤ M i j := mul_nonneg (Nat.cast_nonneg _) (hs i).le
  have hd (i) : 0 ≤ D i := sum_nonneg fun j _ => hm j i
  have hdet : (M - diagonal D).det = 0 := by
    apply exists_vecMul_eq_zero_iff.mp
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      obtain ⟨i⟩ := hn
      exact one_ne_zero (congrFun h i : (1 : ℝ) = 0)
    · rw [vecMul_sub, sub_eq_zero]
      ext i
      rw [vecMul_diagonal]
      simp [vecMul, dotProduct, D]
  obtain ⟨w, hw, heq⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  rw [sub_mulVec, sub_eq_zero] at heq
  let v := fun i => |w i|
  have hv (i) : 0 ≤ v i := abs_nonneg _
  have bound (i) : D i * v i ≤ ∑ j, M i j * v j := by
    have hh := congrFun heq i
    rw [mulVec_diagonal] at hh
    calc
      _ = |D i * w i| := by rw [abs_mul, abs_of_nonneg (hd i)]
      _ = |∑ j, M i j * w j| := by rw [← hh]; rfl
      _ ≤ ∑ j, |M i j * w j| := abs_sum_le_sum_abs _ _
      _ = _ := sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hm i j)]
  -- Equality holds in every row, since both sides have the same total.
  have eqv (i) : D i * v i = ∑ j, M i j * v j := by
    apply (sum_eq_sum_iff_of_le (s := univ) (fun j _ => bound j)).mp _ i (mem_univ i)
    simp only [D, sum_mul]
    rw [sum_comm]
  have vp (i) : 0 < v i := by
    by_contra! h
    apply hw
    have zero (j) : v j = 0 := by
      induction hconn i j with
      | refl => exact le_antisymm h (hv i)
      | @tail k l _ edge ih =>
        have hz := eqv k
        rw [ih, mul_zero] at hz
        have hkl := (sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (hm k j) (hv j))).mp hz.symm l (mem_univ l)
        have pos : 0 < M k l := mul_pos
          (Nat.cast_pos.mpr (List.count_pos_iff.mpr edge)) (hs k)
        exact (mul_eq_zero.mp hkl).resolve_left pos.ne'
    ext j
    exact abs_eq_zero.mp (zero j)
  have strict (i) : (e i).coef * v i < ∑ j, ((e i).subVars.count j : ℝ) * v j := by
    apply lt_of_mul_lt_mul_left _ (hs i).le
    rw [mul_sum]
    calc
      _ = (e i).coef * s i * v i := by ring
      _ < D i * v i := mul_lt_mul_of_pos_right (hbal i) (vp i)
      _ = _ := by
        rw [eqv]
        apply sum_congr rfl
        intro j _
        simp only [M, of_apply]
        ring
  -- Exponentiation turns the strict linear inequalities into a supersolution.
  let u := fun i => Real.exp (-v i)
  have hu (i) : 0 < u i := Real.exp_pos _
  have gap (i) : 0 < (e i).val (u i) u := by
    have H := strict i
    cases E : e i with
    | prod j k =>
      rw [E] at H
      simp [Eqn.coef, Eqn.subVars, List.count_cons, add_mul, sum_add_distrib,
        ite_mul] at H
      simp only [Eqn.val, u, sub_pos, ← Real.exp_add, Real.exp_lt_exp]
      linarith
    | lin j =>
      rw [E] at H
      simp [Eqn.coef, Eqn.subVars, List.count_cons, ite_mul] at H
      simp only [Eqn.val, u, sub_pos, Real.exp_lt_exp]
      linarith
    | sq j =>
      rw [E] at H
      simp [Eqn.coef, Eqn.subVars, List.count_cons, ite_mul] at H
      simp only [Eqn.val, u, sub_pos, pow_two, ← Real.exp_add, Real.exp_lt_exp]
      linarith
  let ratio := fun i => (e i).val (u i) u * a i / s i
  obtain ⟨k, _, hk⟩ := exists_min_image univ ratio univ_nonempty
  let t := ratio k
  have ht : 0 < t := div_pos (mul_pos (gap k) (ha k)) (hs k)
  let r := fun i => t * s i / a i
  have hr (i) : 0 < r i := div_pos (mul_pos ht (hs i)) (ha i)
  have hrle (i) : r i ≤ (e i).val (u i) u :=
    (div_le_iff₀ (ha i)).mpr ((le_div_iff₀ (hs i)).mp (hk i (mem_univ i)))
  let F : (Fin n → ℝ) → Fin n → ℝ := fun x i =>
    match e i with
    | .prod j l => x j * x l + r i
    | .lin j => x j + r i
    | .sq j => Real.sqrt (x j + r i)
  have fp (x : Fin n → ℝ) (hx : 0 ≤ x) (i) : 0 < F x i := by
    dsimp only [F]
    cases e i with
    | prod j l => exact add_pos_of_nonneg_of_pos (mul_nonneg (hx j) (hx l)) (hr i)
    | lin j => exact add_pos_of_nonneg_of_pos (hx j) (hr i)
    | sq j => exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hx j) (hr i))
  have fm (x y : Fin n → ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : F x ≤ F y := by
    intro i
    dsimp only [F]
    cases e i with
    | prod j l => exact add_le_add (mul_le_mul (hxy j) (hxy l) (hx l) ((hx j).trans (hxy j))) le_rfl
    | lin j => exact add_le_add (hxy j) le_rfl
    | sq j => exact Real.sqrt_le_sqrt (add_le_add (hxy j) le_rfl)
  have fu : F u ≤ u := by
    intro i
    have H := hrle i
    dsimp only [F]
    cases E : e i with
    | prod j l => simp only [E, Eqn.val] at H; linarith
    | lin j => simp only [E, Eqn.val] at H; linarith
    | sq j =>
      simp only [E, Eqn.val] at H
      exact Real.sqrt_le_iff.mpr ⟨(hu i).le, by linarith⟩
  -- Tarski's theorem on the closed order interval [0,u].
  have h0u : (0 : Fin n → ℝ) ≤ u := fun i => (hu i).le
  let _ : Fact ((0 : Fin n → ℝ) ≤ u) := ⟨h0u⟩
  let X := Set.Icc (0 : Fin n → ℝ) u
  let T : ↥X →o ↥X :=
    { toFun := fun x => ⟨F x.val, fun i => (fp _ x.property.1 i).le,
        (fm _ _ x.property.1 x.property.2).trans fu⟩
      monotone' := fun x y h => fm _ _ x.property.1 h }
  let x := (OrderHom.lfp T).val
  have hx : 0 ≤ x := (OrderHom.lfp T).property.1
  have fixx : F x = x := congrArg Subtype.val (OrderHom.map_lfp T)
  have ex (i) : (e i).val (x i) x = r i := by
    have H := congrFun fixx i
    dsimp only [F] at H
    cases E : e i with
    | prod j l => rw [E] at H; simp only [Eqn.val]; linarith
    | lin j => rw [E] at H; simp only [Eqn.val]; linarith
    | sq j =>
      rw [E] at H
      have hh := Real.sq_sqrt (add_pos_of_nonneg_of_pos (hx j) (hr i)).le
      change Real.sqrt (x j + r i) = x i at H
      rw [H] at hh
      simp only [Eqn.val]
      linarith
  have scaled (i) : a i * (e i).val (x i) x = t * s i := by
    rw [ex, mul_comm]
    exact div_mul_cancel₀ _ (ha i).ne'
  refine ⟨x, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact congrFun fixx i ▸ fp x hx i
  · rw [scaled]
    exact mul_pos ht (hs i)
  · simp only [scaled]
    simp_rw [mul_left_comm _ t, ← mul_sum]
    exact mul_lt_mul_of_pos_left (hbal i) ht
