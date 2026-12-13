import OMAStatements.S_mo_322657
import Mathlib

-- Problem: mo-322657
-- Upstream: https://mathoverflow.net/questions/322657
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_322657
open OMA.S_mo_322657
open scoped nonZeroDivisors NumberField Classical
open NumberField NumberField.InfinitePlace NumberField.Units dirichletUnitTheorem
variable {K : Type} [Field K] [NumberField K]

lemma reduceLog (b : LogBasis K) (hb : IsUnitBasis b) (v : logSpace K) :
    ∃ u : (𝓞 K)ˣ, ‖v + logEmbedding K (Additive.ofMul u)‖ ≤ ∑ i, ‖b i‖ := by
  choose u hu using hb
  let z := ∑ i, ⌊b.repr v i⌋ • Additive.ofMul (u i)
  refine ⟨(-z).toMul, ?_⟩
  have he : v + logEmbedding K (-z) = ∑ i, Int.fract (b.repr v i) • b i := by
    simp only [z, map_neg, map_sum, map_zsmul, hu, Int.fract, sub_smul,
      Int.cast_smul_eq_zsmul, Finset.sum_sub_distrib, b.sum_repr]
    rw [sub_eq_add_neg]
  change ‖v + logEmbedding K (-z)‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

lemma logTotal (x : 𝓞 K) (hx : (x : K) ≠ 0) :
    ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w (x : K)) =
      Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  have h : (Ideal.absNorm (Ideal.span {x}) : ℝ) =
      ∏ w : InfinitePlace K, w (x : K) ^ mult w := by
    rw [Ideal.absNorm_span_singleton, prod_eq_abs_norm, Nat.cast_natAbs, Int.cast_abs,
      ← Rat.cast_intCast, Algebra.coe_norm_int, Rat.cast_abs]
  rw [h, Real.log_prod (fun w _ => pow_ne_zero _ (pos_iff.mpr hx).ne')]
  simp only [Real.log_pow]

lemma boxFinite (K : Type) [Field K] [NumberField K] (R : ℕ) : Finite (IntegerBox K R) := by
  have h := Embeddings.finite_of_norm_le K ℂ R
  let f : IntegerBox K R → ↥{x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (R : ℝ)} :=
    fun x => ⟨x.val, x.val.property, fun φ => x.property (InfinitePlace.mk φ)⟩
  let := h.fintype
  exact Finite.of_injective f fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun t : ↥{x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (R : ℝ)} => t.val) he))

lemma bound (b : LogBasis K) (y : 𝓞 K) (hy : (y : K) ≠ 0)
    (hn : Ideal.absNorm (Ideal.span {y}) ≤ idealBound K ^ 3)
    (hs : ∀ w : InfinitePlace K, w ≠ w₀ →
      |(mult w : ℝ) * Real.log (w (y : K))| ≤ ∑ i, ‖b i‖)
    (w : InfinitePlace K) : w (y : K) ≤ generatorBound b := by
  let S := ∑ i, ‖b i‖
  let F := fun t : InfinitePlace K => (mult t : ℝ) * Real.log (t (y : K))
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 1 ≤ (idealBound K : ℝ) := by rw [Nat.one_le_cast]; exact le_max_left _ _
  have hL := Real.log_nonneg (one_le_pow₀ hB (n := 3))
  have hc : (1 : ℝ) ≤ (Fintype.card (InfinitePlace K) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := InfinitePlace K)
  unfold generatorBound
  rw [Nat.card_eq_fintype_card, ← Real.log_le_iff_le_exp (pos_iff.mpr hy)]
  by_cases hp : Real.log (w (y : K)) ≤ 0
  · exact hp.trans (add_nonneg hL (mul_nonneg (by positivity) hS))
  have hm : (1 : ℝ) ≤ mult w := by exact_mod_cast (mult_pos (w := w))
  refine (le_mul_of_one_le_left (le_of_not_ge hp) hm).trans ?_
  by_cases hw : w = w₀
  · subst w
    have ht := logTotal y hy
    change ∑ t, F t = _ at ht
    rw [Fintype.sum_eq_add_sum_subtype_ne F w₀] at ht
    have hl : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) ≤
        Real.log ((idealBound K : ℝ) ^ 3) := by
      apply Real.log_le_log _ (by exact_mod_cast hn)
      rw [Nat.cast_pos, Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff,
        Ideal.span_singleton_eq_bot]
      exact RingOfIntegers.coe_ne_zero_iff.mp hy
    have ha : ‖∑ t : {t : InfinitePlace K // t ≠ w₀}, F t‖ ≤
        (Fintype.card (InfinitePlace K) : ℝ) * S := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ S
        (fun t _ => by rw [Real.norm_eq_abs]; exact hs _ t.property)).trans ?_)
      rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _) hS
    rw [Real.norm_eq_abs] at ha
    change F w₀ ≤ _ + _ * S
    linarith [(abs_le.mp ha).1]
  · exact (le_abs_self _).trans ((hs w hw).trans
      ((le_mul_of_one_le_left hS hc).trans (le_add_of_nonneg_left hL)))

lemma generator (b : LogBasis K) (hb : IsUnitBasis b) (R : ℕ) (hR : generatorBound b < R)
    (I : (Ideal (𝓞 K))⁰) (hn : Ideal.absNorm I.val ≤ idealBound K ^ 3) :
    FoundGenerator R I.val ↔ Submodule.IsPrincipal I.val := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, hx.symm⟩
  intro hi
  obtain ⟨x, hx⟩ := hi.principal
  change I.val = Ideal.span {x} at hx
  have hnz : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  have hx0 : (x : K) ≠ 0 := by
    apply RingOfIntegers.coe_ne_zero_iff.mpr
    intro he
    apply hnz
    rw [hx, he, Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  let v : logSpace K := fun t => (mult t.val : ℝ) * Real.log (t.val (x : K))
  obtain ⟨u, hu⟩ := reduceLog b hb v
  let y := x * u.val
  have he : Ideal.span {y} = I.val := (Ideal.span_singleton_mul_right_unit u.isUnit x).trans hx.symm
  have hy : (y : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr
    (mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mp hx0) u.ne_zero)
  refine ⟨⟨y, fun w => (bound b y hy (he.symm ▸ hn) ?_ w).trans hR.le⟩, he⟩
  intro t ht
  have hp := (norm_le_pi_norm (v + logEmbedding K (Additive.ofMul u)) ⟨t, ht⟩).trans hu
  rw [Real.norm_eq_abs, Pi.add_apply, logEmbedding_component] at hp
  change |(mult t : ℝ) * Real.log (t ((x : K) * (u : K)))| ≤ _
  rw [map_mul, Real.log_mul (pos_iff.mpr hx0).ne' (Units.pos_at_place _ _).ne', mul_add]
  exact hp

lemma solveField (K : Type) [Field K] [NumberField K] :
    Finite (SmallIdeal K) ∧
    (∃ b : LogBasis K, IsUnitBasis b) ∧
    Function.Surjective (fun I : SmallIdeal K => ClassGroup.mk0 I.1) ∧
    ∀ (b : LogBasis K), IsUnitBasis b → ∀ (R : ℕ), generatorBound b < (R : ℝ) →
      Finite (IntegerBox K R) ∧
      (∀ I : (Ideal (𝓞 K))⁰, Ideal.absNorm I.1 ≤ idealBound K ^ 3 →
        (FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1)) ∧
      ∀ I J T : SmallIdeal K,
        Entry R I J T ↔ ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1 = ClassGroup.mk0 T.1 := by
  have surj : Function.Surjective (fun I : SmallIdeal K => ClassGroup.mk0 I.1) := by
    intro C
    obtain ⟨I, hi, h⟩ := exists_ideal_in_class_of_norm_le C
    exact ⟨⟨I, le_max_of_le_right (Nat.cast_le.mp (h.trans (Nat.le_ceil _)))⟩, hi⟩
  refine ⟨(Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) (idealBound K)).to_subtype,
    ?_, surj, ?_⟩
  · refine ⟨(basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K), fun i =>
      ⟨fundSystem K i, ?_⟩⟩
    rw [logEmbedding_fundSystem, Module.Basis.ofZLatticeBasis_apply]
  intro b hb R hR
  have gen := generator b hb R hR
  refine ⟨boxFinite K R, gen, ?_⟩
  intro I J T
  have test (A : (Ideal (𝓞 K))⁰) (ha : Ideal.absNorm A.val ≤ idealBound K ^ 3) :
      FoundGenerator R A.val ↔ ClassGroup.mk0 A = 1 :=
    (gen A ha).trans (ClassGroup.mk0_eq_one_iff A.property).symm
  have tri (L : SmallIdeal K) :
      FoundGenerator R (I.val.val * J.val.val * L.val.val) ↔
      ClassGroup.mk0 I.val * ClassGroup.mk0 J.val * ClassGroup.mk0 L.val = 1 := by
    rw [← map_mul, ← map_mul]
    refine test (I.val * J.val * L.val) ?_
    change Ideal.absNorm (I.val.val * J.val.val * L.val.val) ≤ _
    rw [map_mul, map_mul, pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul I.property J.property) L.property
  have pair (L : SmallIdeal K) :
      FoundGenerator R (T.val.val * L.val.val) ↔
      ClassGroup.mk0 T.val * ClassGroup.mk0 L.val = 1 := by
    rw [← map_mul]
    refine test (T.val * L.val) ?_
    change Ideal.absNorm (T.val.val * L.val.val) ≤ _
    rw [map_mul, pow_succ, sq]
    exact (Nat.mul_le_mul T.property L.property).trans
      (Nat.le_mul_of_pos_right _ (show 1 ≤ idealBound K from le_max_left _ _))
  constructor
  · rintro ⟨L, h, k⟩
    exact mul_right_cancel (((tri L).mp h).trans ((pair L).mp k).symm)
  intro h
  obtain ⟨L, hl⟩ := surj (ClassGroup.mk0 T.val)⁻¹
  change ClassGroup.mk0 L.val = _ at hl
  exact ⟨L, (tri L).mpr (by rw [h, hl, mul_inv_cancel]),
    (pair L).mpr (by rw [hl, mul_inv_cancel])⟩

end OMA.Aux_mo_322657

theorem OMA.solution : type_of% @OMA.S_mo_322657.main := by
  intro n inst H
  exact OMA.Aux_mo_322657.solveField (OMA.S_mo_322657.FieldOf n H)
