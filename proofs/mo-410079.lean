import OMAStatements.S_mo_410079
import Mathlib

-- Problem: mo-410079
-- Upstream: https://mathoverflow.net/questions/410079
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_410079

open OMA.S_mo_410079
open scoped BigOperators

private theorem four_features (x : Input 4) : features x = fourFeatures x := by
  have h₁ : (Finset.univ : Finset (Fin 4)).powersetCard 1 =
      {{0}, {1}, {2}, {3}} := by decide
  have h₂ : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have h₃ : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  have h₄ : (Finset.univ : Finset (Fin 4)).powersetCard 4 =
      {{0, 1, 2, 3}} := by decide
  funext i
  fin_cases i
  · change (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 1, ∏ j ∈ s, x j) = _
    rw [h₁]
    simp (disch := decide) [fourFeatures, Finset.sum_insert, add_assoc]
  · change (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ j ∈ s, x j) = _
    rw [h₂]
    simp (disch := decide) [fourFeatures, Finset.sum_insert, Finset.prod_insert, add_assoc]
  · change (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3, ∏ j ∈ s, x j) = _
    rw [h₃]
    simp (disch := decide) [fourFeatures, Finset.sum_insert, Finset.prod_insert,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, add_assoc, mul_assoc]
  · change (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 4, ∏ j ∈ s, x j) = _
    rw [h₄]
    simp (disch := decide) [fourFeatures, Finset.prod_insert, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, mul_assoc]

private theorem quadratic_correction (x : Input 4) :
    features x 1 = printedQuadratic x + x 0 * x 3 := by
  rw [four_features]
  change x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 = _
  unfold printedQuadratic
  ring

private def firstInput : Input 4 := ![1, 0, 0, 1]

private def secondInput : Input 4 := ![2, 0, 0, 0]

private theorem printed_not_invariant : ¬ invariant printedQuadratic := by
  intro h
  have he := h firstInput (Equiv.swap 1 3)
  have hπ : firstInput ∘ Equiv.swap 1 3 = (![1, 1, 0, 0] : Input 4) := by
    funext i
    fin_cases i <;> rfl
  rw [hπ] at he
  norm_num [printedQuadratic, firstInput, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at he

private def coordinates {d : ℕ} (x : Input d) : Multiset ℝ :=
  (Finset.univ : Finset (Fin d)).val.map x

private theorem feature_eq_esymm {d : ℕ} (x : Input d) (i : Fin d) :
    features x i = (coordinates x).esymm (i.val + 1) :=
  (Finset.esymm_map_val x _ _).symm

private theorem features_perm {d : ℕ} (x : Input d) (π : Equiv.Perm (Fin d)) :
    features (x ∘ π) = features x := by
  have hc : coordinates (x ∘ π) = coordinates x := by
    unfold coordinates
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  funext i
  simp only [feature_eq_esymm, hc]

private theorem feature_orbit (d : ℕ) (x y : Input d) :
    features x = features y ↔ ∃ π : Equiv.Perm (Fin d), y = x ∘ π := by
  classical
  constructor
  · intro h
    have hc (z : Input d) : (coordinates z).card = d := by simp [coordinates]
    have hs (j : ℕ) (hj : j ≤ d) :
        (coordinates x).esymm j = (coordinates y).esymm j := by
      cases j with
      | zero => simp [Multiset.esymm]
      | succ k =>
        let i : Fin d := ⟨k, by omega⟩
        simpa only [feature_eq_esymm] using congrFun h i
    have hp : ((coordinates x).map fun t => Polynomial.X - Polynomial.C t).prod =
        ((coordinates y).map fun t => Polynomial.X - Polynomial.C t).prod := by
      rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc, hc]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hs j (by have := Finset.mem_range.mp hj; omega)]
    have he : coordinates x = coordinates y := by
      simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hp
    have hcard (z : Input d) (a : ℝ) :
        Fintype.card {i // z i = a} = (coordinates z).count a := by
      rw [Fintype.card_subtype, coordinates, Multiset.count_map]
      simp only [Finset.filter_val, Finset.card, eq_comm (a := a)]
    let e (a : ℝ) : {i // y i = a} ≃ {i // x i = a} :=
      Fintype.equivOfCardEq (by rw [hcard, hcard, he])
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨π, rfl⟩
    exact (features_perm x π).symm

private theorem continuous_features (d : ℕ) : Continuous (features (d := d)) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun s _ => continuous_finsetProd _ fun j _ => continuous_apply j

private theorem printed_collision :
    ∃ (f : C(Input 4, ℝ)) (K : Set (Input 4)), invariant f ∧ IsCompact K ∧
      ∀ g : Input 4 → ℝ, ∃ x ∈ K, (1 / 2 : ℝ) ≤ |g (printedFeatures x) - f x| := by
  let f : C(Input 4, ℝ) := ⟨fun x => features x 1, (continuous_apply 1).comp (continuous_features 4)⟩
  have h₁ : f firstInput = 1 := by
    change features firstInput 1 = 1
    rw [four_features]
    norm_num [fourFeatures, firstInput, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  have h₂ : f secondInput = 0 := by
    change features secondInput 1 = 0
    rw [four_features]
    norm_num [fourFeatures, secondInput, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  have hp : printedFeatures firstInput = printedFeatures secondInput := by
    funext i
    fin_cases i <;> norm_num [printedFeatures, printedQuadratic, fourFeatures, firstInput,
      secondInput, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
  refine ⟨f, {firstInput, secondInput}, ?_, isCompact_singleton.insert _, ?_⟩
  · intro x π
    exact congrFun (features_perm x π) 1
  · intro g
    by_cases h : (1 / 2 : ℝ) ≤ g (printedFeatures firstInput)
    · refine ⟨secondInput, by simp, ?_⟩
      rw [h₂, ← hp, sub_zero]
      exact h.trans (le_abs_self _)
    · refine ⟨firstInput, by simp, ?_⟩
      rw [h₁]
      have h' := lt_of_not_ge h
      have hb := neg_le_abs (g (printedFeatures firstInput) - 1)
      linarith

private theorem factor_on_compact (d : ℕ) (f : C(Input d, ℝ)) (K : Set (Input d))
    (hf : invariant f) (hK : IsCompact K) :
    ∃ g : C(Input d, ℝ), ∀ x ∈ K, g (features x) = f x := by
  let L : Set (Input d) := features '' K
  let p : K → L := fun x => ⟨features x, ⟨x, x.property, rfl⟩⟩
  have hp : Continuous p := ((continuous_features d).comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective p := by
    rintro ⟨z, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hq := hp.isClosedMap.isQuotientMap hp hs
  let g : L → ℝ := fun z => f (hs z).choose
  have hg (x : K) : g (p x) = f x := by
    let y := (hs (p x)).choose
    have hy : p y = p x := (hs (p x)).choose_spec
    have hxy : features (x : Input d) = features (y : Input d) :=
      (congrArg Subtype.val hy).symm
    obtain ⟨π, hπ⟩ := (feature_orbit d _ _).mp hxy
    change f (y : Input d) = f x
    rw [hπ]
    exact hf x π
  have hgc : Continuous g := hq.continuous_iff.mpr (by
    have he : g ∘ p = fun x : K => f x := funext hg
    rw [he]
    exact f.continuous.comp continuous_subtype_val)
  have hL : IsClosed L := (hK.image (continuous_features d)).isClosed
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hL (⟨g, hgc⟩ : C(L, ℝ))
  refine ⟨G, fun x hx => ?_⟩
  exact (ContinuousMap.congr_fun hG (p ⟨x, hx⟩)).trans (hg ⟨x, hx⟩)

private theorem approximation_transfer (d : ℕ) (σ : ℝ → ℝ)
    (h : ordinaryApproximation d σ) : invariantApproximation d σ := by
  intro f K hf hK ε hε
  obtain ⟨g, hg⟩ := factor_on_compact d f K hf hK
  obtain ⟨N, c, w, b, hab⟩ := h g (features '' K) (hK.image (continuous_features d)) ε hε
  refine ⟨N, c, w, b, ?_, ?_⟩
  · intro x π
    simp only [Function.comp_apply, features_perm]
  · intro x hx
    rw [← hg x hx]
    exact hab (features x) ⟨x, hx, rfl⟩

private noncomputable def expLinear {d : ℕ} (w : Input d) : C(Input d, ℝ) :=
  ⟨fun z => Real.exp (∑ i, w i * z i),
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i))⟩

private theorem expLinear_zero (d : ℕ) : expLinear (0 : Input d) = 1 := by
  ext z
  simp [expLinear]

private theorem expLinear_add {d : ℕ} (w v : Input d) :
    expLinear (w + v) = expLinear w * expLinear v := by
  ext z
  simp [expLinear, Pi.add_apply, add_mul, Finset.sum_add_distrib, Real.exp_add]

private noncomputable def expAlgebra (d : ℕ) : Subalgebra ℝ C(Input d, ℝ) :=
  let S := Set.range (expLinear (d := d))
  let P := Submodule.span ℝ S
  P.toSubalgebra (by
    rw [← expLinear_zero d]
    exact Submodule.subset_span ⟨0, rfl⟩) (by
    intro f g hf hg
    have hmul : P * P ≤ P := by
      change Submodule.span ℝ S * Submodule.span ℝ S ≤ Submodule.span ℝ S
      rw [Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨w + v, expLinear_add w v⟩
    exact hmul (Submodule.mul_mem_mul hf hg))

private theorem expAlgebra_separates (d : ℕ) : (expAlgebra d).SeparatesPoints := by
  classical
  intro x y hxy
  have he : ∃ i : Fin d, x i ≠ y i := by
    by_contra hn
    push Not at hn
    exact hxy (funext hn)
  obtain ⟨i, hi⟩ := he
  let w : Input d := fun j => if j = i then 1 else 0
  have hw (z : Input d) : expLinear w z = Real.exp (z i) := by
    change Real.exp (∑ j, w j * z j) = _
    simp [w, ite_mul]
  refine ⟨(expLinear w : Input d → ℝ), ⟨expLinear w, Submodule.subset_span ⟨w, rfl⟩, rfl⟩, ?_⟩
  rw [hw, hw]
  exact fun h => hi (Real.exp_injective h)

private theorem exponential_approximation (d : ℕ) : ordinaryApproximation d Real.exp := by
  classical
  intro g L hL ε hε
  obtain ⟨f, hf, hfg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (expAlgebra_separates d) g hL hε
  change f ∈ Submodule.span ℝ (Set.range (expLinear (d := d))) at hf
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let e := a.support.equivFin.symm
  refine ⟨a.support.card, fun n => a (e n), fun n => ↑(e n), fun _ => 0, ?_⟩
  intro z hz
  have he : network Real.exp a.support.card (fun n => a (e n)) (fun n => ↑(e n))
      (fun _ => 0) z = f z := by
    have hae := congrArg (fun h : C(Input d, ℝ) => h z) ha
    change (∑ w ∈ a.support, a w • expLinear w) z = f z at hae
    rw [← hae]
    simp only [network, add_zero, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach a.support]
    exact e.sum_comp (fun w : a.support => a w * expLinear w z)
  rw [he]
  simpa only [Real.norm_eq_abs] using hfg z hz

end OMA.Aux_mo_410079

theorem OMA.solution : type_of% @OMA.S_mo_410079.main := by
  open OMA.Aux_mo_410079 in
  exact ⟨four_features, quadratic_correction, printed_not_invariant, printed_collision,
    feature_orbit, factor_on_compact, approximation_transfer,
    fun d => approximation_transfer d Real.exp (exponential_approximation d)⟩
