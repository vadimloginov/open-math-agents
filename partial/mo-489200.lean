import OMAStatements.S_mo_489200
import Mathlib
-- ID: mo-489200
-- UTC: 2026-12-23T01:21:17Z
-- SHA: dc1d807a00306ccb6161eff6d2aa41065322fee9
-- Model: GPT-6
-- Remaining: derive the finite list of area formulas geometrically and
-- exhibit rational rectangle data attaining degree six.

open Polynomial IntermediateField Algebra Filter Topology OMA.S_mo_489200

-- A continuous choice among finitely many quartic numerators over a common
-- cubic denominator. No differentiability at changes of formula is assumed.
theorem OMA.partial_1 (f : ℝ → ℝ) (x : ℝ) (hc : ContinuousAt f x)
    (hm : IsLocalMax f x) (q : ℚ[X]) (s : Finset ℚ[X])
    (hq : q.natDegree ≤ 3) (hn : aeval x q ≠ 0)
    (hs : ∀ p ∈ s, p.natDegree ≤ 4)
    (cover : ∀ᶠ y in 𝓝 x, ∃ p ∈ s, f y = aeval y p / aeval y q) :
    IsAlgebraic ℚ (f x) ∧ (minpoly ℚ (f x)).natDegree ≤ 6 := by
  obtain ⟨p,hp,e⟩ := cover.self_of_nhds
  have bound (g : ℚ[X]) (hg : g ≠ 0) (hd : g.natDegree ≤ 6) (hz : aeval x g = 0) :
      IsAlgebraic ℚ (f x) ∧ (minpoly ℚ (f x)).natDegree ≤ 6 := by
    have hx : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨g,hg,hz⟩).isIntegral
    let := IntermediateField.adjoin.finiteDimensional hx
    have mem : f x ∈ ℚ⟮x⟯ := (mem_adjoin_simple_iff ℚ _).mpr ⟨p,q,e⟩
    have hi : IsIntegral ℚ (f x) :=
      (isIntegral_of_noetherian (inferInstance : IsNoetherian ℚ ℚ⟮x⟯)
        (⟨f x,mem⟩ : ℚ⟮x⟯)).map (ℚ⟮x⟯).val
    refine ⟨hi.isAlgebraic, ?_⟩
    rw [← IntermediateField.adjoin.finrank hi]
    have incl : ℚ⟮f x⟯ ≤ ℚ⟮x⟯ := adjoin_simple_le_iff.mpr mem
    calc
      _ ≤ Module.finrank ℚ ℚ⟮x⟯ :=
        LinearMap.finrank_le_finrank_of_injective
          (f := (IntermediateField.inclusion incl).toLinearMap)
          (IntermediateField.inclusion incl).injective
      _ = _ := IntermediateField.adjoin.finrank hx
      _ ≤ _ := (natDegree_le_of_dvd (minpoly.dvd ℚ x hz) hg).trans hd
  have dp := hs p hp
  by_cases cross : ∃ r ∈ s, r ≠ p ∧ aeval x r = aeval x p
  · obtain ⟨r, hr, ne, he⟩ := cross
    exact bound (r-p) (sub_ne_zero.mpr ne)
      ((natDegree_sub_le _ _).trans (max_le (by have := hs r hr; omega) (by omega)))
      (by rw [map_sub, he, sub_self])
  let F (y : ℝ) := aeval y p / aeval y q
  have ev : ∀ᶠ y in 𝓝 x, ∀ r ∈ s, f y = aeval y r / aeval y q → r = p := by
    apply (eventually_all_finset s).mpr
    intro r hr
    by_cases h : r = p
    · exact Eventually.of_forall fun _ _ => h
    have ne : f x - aeval x r / aeval x q ≠ 0 := by
      rw [e]
      exact sub_ne_zero.mpr fun he => cross ⟨r,hr,h,((div_left_inj' hn).mp he).symm⟩
    have hcont := hc.sub ((r.hasDerivAt_aeval x).continuousAt.div
      (q.hasDerivAt_aeval x).continuousAt hn)
    filter_upwards [hcont.eventually_ne ne] with y hy
    exact fun he => (hy (sub_eq_zero.mpr he)).elim
  have em : IsLocalMax F x := by
    apply hm.congr
    filter_upwards [ev,cover] with y hy he
    obtain ⟨r,hr,h⟩ := he
    rwa [hy r hr h] at h
  let W := derivative p * q - p * derivative q
  have diff (y : ℝ) (h : aeval y q ≠ 0) : HasDerivAt F (aeval y W / aeval y q ^ 2) y := by
    unfold W
    rw [map_sub, map_mul, map_mul]
    exact
      (p.hasDerivAt_aeval y).div (q.hasDerivAt_aeval y) h
  by_cases hw : W = 0
  · obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp
      ((q.hasDerivAt_aeval x).continuousAt.eventually_ne hn)
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (show x < x+δ by linarith)
    have htmem : (t : ℝ) ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]
      linarith
    have hd (y) (hy : y ∈ Metric.ball x δ) : HasDerivAt F 0 y := by
      simpa only [hw, map_zero, zero_div] using diff y (ball hy)
    have eq : F x = F t := by
      apply (convex_ball x δ).is_const_of_fderivWithin_eq_zero
        (𝕜 := ℝ) _ _ (Metric.mem_ball_self hδ) htmem
      · exact fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
      · intro y hy
        exact (hd y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffWithinAt_of_mem_nhds (Metric.isOpen_ball.mem_nhds hy)) |>.trans (by simp)
    rw [show f x = F x from e, eq]
    change IsAlgebraic ℚ (aeval (algebraMap ℚ ℝ t) p / aeval (algebraMap ℚ ℝ t) q) ∧ _
    simp only [F, show (t : ℝ) = algebraMap ℚ ℝ t from rfl,
      aeval_algebraMap_apply, ← map_div₀]
    exact ⟨isAlgebraic_algebraMap _, by rw [minpoly.eq_X_sub_C]; simp⟩
  apply bound W hw
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le.trans (by have := natDegree_derivative_le p; omega))
    · exact (natDegree_mul_le.trans (by have := natDegree_derivative_le q; omega))
  · exact (div_eq_zero_iff.mp (em.hasDerivAt_eq_zero (diff x hn))).resolve_right (pow_ne_zero _ hn)

open MeasureTheory

-- Continuity of the actual area, including at directions where edge
-- intersections change combinatorial type.
theorem OMA.partial_2 (w h u v : ℚ) (n : ℝ × ℝ) (hn : n ≠ 0) :
    ContinuousAt (overlap w h u v) n := by
  let R := sheet w h
  let T := reflected u v
  have den : n.1 ^ 2 + n.2 ^ 2 ≠ 0 := by
    intro he
    exact hn (Prod.ext (by dsimp; nlinarith [sq_nonneg n.2]) (by dsimp; nlinarith [sq_nonneg n.1]))
  have ct (m : ℝ × ℝ) : Continuous (T m) := by
    unfold T reflected
    simp only [div_eq_mul_inv]
    fun_prop
  have inv : Function.Involutive (T n) := by
    intro z
    ext <;> simp only [T, reflected] <;> field_simp [den] <;> ring
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := T n, invFun := T n, left_inv := inv, right_inv := inv,
      continuous_toFun := ct _, continuous_invFun := ct _ }
  have cr : Convex ℝ R := convex_Icc _ _
  have cv : Convex ℝ (T n ⁻¹' R) := by
    intro x hx y hy a b ha hb hab
    change T n (a • x + b • y) ∈ R
    have eq : T n (a • x + b • y) = a • T n x + b • T n y := by
      rw [show b = 1 - a by linarith]
      ext <;> simp only [T, reflected, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
    rw [eq]
    exact cr hx hy ha hb hab
  have null : ∀ᵐ z ∂volume, T n z ∉ frontier R := by
    rw [ae_iff]
    simp only [not_not]
    change volume (e ⁻¹' frontier R) = 0
    rw [e.preimage_frontier]
    exact cv.addHaar_frontier _
  have closed : IsClosed R := isClosed_Icc
  let S := fun m => R ∩ T m ⁻¹' R
  let A (m) := (S m).indicator (1 : ℝ × ℝ → ℝ)
  have ms (m) : MeasurableSet (S m) := (closed.inter (closed.preimage (ct m))).measurableSet
  have lim : Tendsto (fun m => ∫ z, A m z ∂volume) (𝓝 n) (𝓝 (∫ z, A n z ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence (R.indicator 1)
    · exact Eventually.of_forall fun m =>
        (measurable_one.indicator (ms m)).aestronglyMeasurable
    · refine Eventually.of_forall fun m => Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ R
      · rw [Set.indicator_of_mem hz]
        by_cases hs : z ∈ S m <;> simp [A,hs]
      · have hs : z ∉ S m := fun e => hz e.1
        simp [A,hs,hz]
    · apply (integrable_indicator_iff closed.measurableSet).mpr
      exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)
    · filter_upwards [null] with z hz
      have cont : ContinuousAt (fun m => T m z) n := by
        unfold T reflected
        fun_prop (disch := exact den)
      have ev : ∀ᶠ m in 𝓝 n, T m z ∈ R ↔ T n z ∈ R := by
        by_cases hm : T n z ∈ R
        · have hi : T n z ∈ _root_.interior R := by
            by_contra he
            exact hz ⟨subset_closure hm, he⟩
          filter_upwards [cont (isOpen_interior.mem_nhds hi)] with m hmem
          exact iff_of_true (interior_subset hmem) hm
        · filter_upwards [cont (closed.isOpen_compl.mem_nhds hm)] with m hmem
          exact iff_of_false hmem hm
      apply tendsto_const_nhds.congr'
      filter_upwards [ev] with m he
      have iff : z ∈ S m ↔ z ∈ S n := and_congr_right' he
      by_cases hz : z ∈ S n
      · rw [show A n z = 1 by simp [A,hz], show A m z = 1 by simp [A,iff.mpr hz]]
      · have ho := mt iff.mp hz
        simp [A,ho,hz]
  have area (m) : overlap w h u v m = (∫ z, A m z ∂volume) / 2 := by
    unfold A
    rw [integral_indicator_one (ms m)]
    rfl
  rw [funext area]
  unfold ContinuousAt
  exact lim.div_const _

-- The common denominator t³ - t can vanish. At a simple rational root,
-- continuity recovers the value from one recurrent numerator by slopes.
theorem OMA.partial_3 (f : ℝ → ℝ) (x : ℝ) (hc : ContinuousAt f x)
    (hm : IsLocalMax f x) (s : Finset ℚ[X]) (hs : ∀ p ∈ s, p.natDegree ≤ 4)
    (cover : ∀ y : ℝ, ∃ p ∈ s, f y * (y^3-y) = aeval y p) :
    IsAlgebraic ℚ (f x) ∧ (minpoly ℚ (f x)).natDegree ≤ 6 := by
  let q : ℚ[X] := X^3-X
  have eq (y : ℝ) : aeval y q = y^3-y := by simp [q]
  by_cases hn : aeval x q ≠ 0
  · apply OMA.partial_1 f x hc hm q s _ hn hs
    · filter_upwards [(q.hasDerivAt_aeval x).continuousAt.eventually_ne hn] with y hy
      obtain ⟨p,hp,e⟩ := cover y
      exact ⟨p,hp,(eq_div_iff hy).mpr (by rw [eq]; exact e)⟩
    · exact (natDegree_sub_le _ _).trans (by simp)
  have hz := not_ne_iff.mp hn
  have roots : x = 0 ∨ x = 1 ∨ x = -1 := by
    have e : x * ((x-1)*(x+1)) = 0 := by rw [eq] at hz; linarith
    simpa [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using e
  have dn : aeval x (derivative q) ≠ 0 := by
    rcases roots with h|h|h <;> rw [h] <;> norm_num [q,derivative_pow]
  obtain ⟨t,ht⟩ : ∃ t : ℚ, x = algebraMap ℚ ℝ t := by
    rcases roots with h|h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
  have recur : ∃ᶠ y in 𝓝[≠] x, ∃ p ∈ s, f y * aeval y q = aeval y p := by
    apply Eventually.frequently
    exact Eventually.of_forall fun y => by rw [eq]; exact cover y
  obtain ⟨p,_,fre⟩ := (frequently_exists_finset s).mp recur
  have hl := hc.continuousWithinAt (s := {x}ᶜ)
  have atx : f x * aeval x q = aeval x p :=
    tendsto_nhds_unique_of_frequently_eq
      (hl.mul (q.hasDerivAt_aeval x).continuousAt.continuousWithinAt)
      (p.hasDerivAt_aeval x).continuousAt.continuousWithinAt fre
  have rat : f x = aeval x (derivative p) / aeval x (derivative q) := by
    apply (eq_div_iff dn).mpr
    apply tendsto_nhds_unique_of_frequently_eq
      (hl.tendsto.mul (q.hasDerivAt_aeval x).tendsto_slope)
      (p.hasDerivAt_aeval x).tendsto_slope
    apply fre.mono
    intro y he
    simp only [slope_def_field, ← he, ← atx, hz]
    ring
  rw [rat, ht, aeval_algebraMap_apply, aeval_algebraMap_apply, ← map_div₀]
  exact ⟨isAlgebraic_algebraMap _, by rw [minpoly.eq_X_sub_C]; simp⟩

-- Reduction of the upper bound to a finite family of polynomial area
-- identities in the two slope charts. No assumptions on the breakpoints.
theorem OMA.partial_4 (w h u v : ℚ) (n : ℝ × ℝ)
    (hm : maximizes w h u v n)
    (charts : ∀ d : ℝ → ℝ × ℝ, d = (fun t => (1,t)) ∨ d = (fun t => (t,1)) →
      ∃ s : Finset ℚ[X], (∀ p ∈ s, p.natDegree ≤ 4) ∧
        ∀ t : ℝ, ∃ p ∈ s, overlap w h u v (d t) * (t^3-t) = aeval t p) :
    IsAlgebraic ℚ (overlap w h u v n) ∧
      (minpoly ℚ (overlap w h u v n)).natDegree ≤ 6 := by
  obtain ⟨d,x,k,hd,hk,en⟩ : ∃ (d : ℝ → ℝ × ℝ) (x k : ℝ),
      (d = (fun t => (1,t)) ∨ d = (fun t => (t,1))) ∧ k ≠ 0 ∧ n = k • d x := by
    by_cases h1 : n.1 = 0
    · have h2 : n.2 ≠ 0 := fun e => hm.1 (Prod.ext h1 e)
      exact ⟨fun t => (t,1),0,n.2,Or.inr rfl,h2,by ext <;> simp [h1]⟩
    · exact ⟨fun t => (1,t),n.2/n.1,n.1,Or.inl rfl,h1,by ext <;> simp [mul_div_cancel₀ _ h1]⟩
  have dn (y) : d y ≠ 0 := by rcases hd with hd|hd <;> simp [hd]
  have dc : Continuous d := by rcases hd with hd|hd <;> rw [hd] <;> fun_prop
  have same : reflected u v n = reflected u v (d x) := by
    have nz : (d x).1^2 + (d x).2^2 ≠ 0 := by
      intro he
      exact dn x (Prod.ext (by dsimp; nlinarith [sq_nonneg (d x).2])
        (by dsimp; nlinarith [sq_nonneg (d x).1]))
    rw [en]
    funext z
    have e : (k * (d x).1)^2 + (k * (d x).2)^2 = k^2 * ((d x).1^2 + (d x).2^2) := by ring
    ext <;> simp only [reflected, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,e] <;>
      field_simp [hk,nz]
  have val : overlap w h u v n = overlap w h u v (d x) := by unfold overlap; rw [same]
  rw [val]
  obtain ⟨s,hs,cov⟩ := charts d hd
  apply OMA.partial_3 (fun y => overlap w h u v (d y)) x _ _ s hs cov
  · exact (OMA.partial_2 w h u v _ (dn x)).comp dc.continuousAt
  · exact Eventually.of_forall fun y => (hm.2 _ (dn y)).trans_eq val
