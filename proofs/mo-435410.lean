import OMAStatements.S_mo_435410
import Mathlib

-- Problem: mo-435410
-- Upstream: https://mathoverflow.net/questions/435410
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold ContDiff


namespace MoebP

abbrev E := EuclideanSpace ℝ (Fin 2)

structure N where
  val : E
  h0 : 0 ≤ val 0
  h2 : val 0 < 2

theorem N.ext' {p q : N} (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

noncomputable def S (y : E) : E := !₂[y 0 - 2, - y 1]
noncomputable def T (y : E) : E := !₂[y 0 + 2, - y 1]

theorem S0 (y : E) : S y 0 = y 0 - 2 := by simp [S]
theorem S1 (y : E) : S y 1 = - y 1 := by simp [S]
theorem T0 (y : E) : T y 0 = y 0 + 2 := by simp [T]
theorem T1 (y : E) : T y 1 = - y 1 := by simp [T]
theorem ext2 {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
theorem ST (y : E) : S (T y) = y := ext2 (by rw [S0, T0]; ring) (by rw [S1, T1]; ring)
theorem TS (y : E) : T (S y) = y := ext2 (by rw [T0, S0]; ring) (by rw [T1, S1]; ring)

theorem cd (i : Fin 2) : ContDiff ℝ ∞ (fun y : E => y i) := by fun_prop
theorem Ssm : ContDiff ℝ ∞ S := by
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · show ContDiff ℝ ∞ (fun y => S y 0)
    rw [funext S0]; exact (cd 0).sub contDiff_const
  · show ContDiff ℝ ∞ (fun y => S y 1)
    rw [funext S1]; exact (cd 1).neg
theorem Tsm : ContDiff ℝ ∞ T := by
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · show ContDiff ℝ ∞ (fun y => T y 0)
    rw [funext T0]; exact (cd 0).add contDiff_const
  · show ContDiff ℝ ∞ (fun y => T y 1)
    rw [funext T1]; exact (cd 1).neg

open Classical in
noncomputable def c (y : E) : N :=
  if h : 0 ≤ y 0 ∧ y 0 < 2 then ⟨y, h.1, h.2⟩ else ⟨0, by simp, by simp⟩

theorem c_val {y : E} (h0 : 0 ≤ y 0) (h2 : y 0 < 2) : (c y).val = y := by
  simp [c, h0, h2]
theorem c_self (p : N) : c p.val = p := N.ext' (c_val p.h0 p.h2)

noncomputable def A : PartialEquiv N E where
  toFun p := p.val
  invFun := c
  source := {p | p.val 0 ≠ 0}
  target := {y | 0 < y 0 ∧ y 0 < 2}
  map_source' p hp := ⟨lt_of_le_of_ne p.h0 (Ne.symm hp), p.h2⟩
  map_target' y hy := by
    show (c y).val 0 ≠ 0
    rw [c_val hy.1.le hy.2]; exact hy.1.ne'
  left_inv' p _ := c_self p
  right_inv' y hy := c_val hy.1.le hy.2

open Classical in
noncomputable def fB (p : N) : E := if p.val 0 < 1 then p.val else S p.val
open Classical in
noncomputable def uB (y : E) : E := if 0 ≤ y 0 then y else T y

theorem uB_val {y : E} (h : -1 < y 0 ∧ y 0 < 1) : (c (uB y)).val = uB y := by
  unfold uB
  split_ifs with h0
  · exact c_val h0 (by linarith [h.2])
  · have h0 := not_le.1 h0
    exact c_val (by rw [T0]; linarith [h.1]) (by rw [T0]; linarith)

noncomputable def B : PartialEquiv N E where
  toFun := fB
  invFun y := c (uB y)
  source := {p | p.val 0 ≠ 1}
  target := {y | -1 < y 0 ∧ y 0 < 1}
  map_source' p hp := by
    show -1 < fB p 0 ∧ fB p 0 < 1
    have h0 := p.h0
    have h2 := p.h2
    unfold fB
    split_ifs with h
    · exact ⟨by linarith, h⟩
    · have : 1 < p.val 0 := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hp)
      rw [S0]; constructor <;> linarith
  map_target' y hy := by
    show (c (uB y)).val 0 ≠ 1
    rw [uB_val hy]; unfold uB
    split_ifs with h
    · exact hy.2.ne
    · rw [T0]; intro h'; linarith [hy.1]
  left_inv' p hp := by
    show c (uB (fB p)) = p
    have h0 := p.h0
    have h2 := p.h2
    have : uB (fB p) = p.val := by
      unfold fB
      split_ifs with h
      · simp [uB, h0]
      · have : ¬ (0 ≤ S p.val 0) := by rw [S0]; linarith
        rw [uB, if_neg this, TS]
    rw [this, c_self]
  right_inv' y hy := by
    show fB (c (uB y)) = y
    unfold fB
    rw [uB_val hy]; unfold uB
    split_ifs with h h' h'
    · rfl
    · exact absurd hy.2 h'
    · rw [T0] at h'; linarith [hy.1]
    · exact ST y

theorem cont (i : Fin 2) : Continuous (fun y : E => y i) := (cd i).continuous

theorem tAB {y : E} (hy : 0 < y 0 ∧ y 0 < 2) :
    B (A.symm y) = if y 0 < 1 then y else S y := by
  show fB (c y) = _
  unfold fB
  rw [c_val hy.1.le hy.2]
theorem tBA {y : E} (hy : -1 < y 0 ∧ y 0 < 1) : A (B.symm y) = uB y := uB_val hy

theorem srcAB : (A.symm.trans B).source = {y | 0 < y 0 ∧ y 0 < 2} ∩ {y | y 0 ≠ 1} := by
  ext y
  show (y ∈ A.target ∧ (c y).val 0 ≠ 1) ↔ _
  constructor
  · rintro ⟨h, h'⟩; rw [c_val h.1.le h.2] at h'; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; refine ⟨h, ?_⟩; rw [c_val h.1.le h.2]; exact h'
theorem srcBA : (B.symm.trans A).source = {y | -1 < y 0 ∧ y 0 < 1} ∩ {y | y 0 ≠ 0} := by
  ext y
  show (y ∈ B.target ∧ (c (uB y)).val 0 ≠ 0) ↔ _
  have key : (-1 < y 0 ∧ y 0 < 1) → (uB y 0 ≠ 0 ↔ y 0 ≠ 0) := by
    intro h
    unfold uB
    split_ifs with h0
    · rfl
    · rw [T0]; constructor
      · intro _ h'; exact h0 h'.ge
      · intro _ h'; linarith [h.1]
  constructor
  · rintro ⟨h, h'⟩; rw [uB_val h] at h'; exact ⟨h, (key h).1 h'⟩
  · rintro ⟨h, h'⟩; refine ⟨h, ?_⟩; rw [uB_val h]; exact (key h).2 h'

theorem oA : IsOpen {y : E | 0 < y 0 ∧ y 0 < 2} :=
  (isOpen_lt continuous_const (cont 0)).inter (isOpen_lt (cont 0) continuous_const)
theorem oB : IsOpen {y : E | -1 < y 0 ∧ y 0 < 1} :=
  (isOpen_lt continuous_const (cont 0)).inter (isOpen_lt (cont 0) continuous_const)
theorem one (r : ℝ) : IsOpen {y : E | y 0 ≠ r} := isOpen_ne_fun (cont 0) continuous_const

theorem smAB : ContDiffOn ℝ ∞ (A.symm.trans B) (A.symm.trans B).source := by
  rw [srcAB]
  rintro y ⟨hy, hy1⟩
  apply ContDiffAt.contDiffWithinAt
  have hn : ∀ᶠ z in nhds y, 0 < z 0 ∧ z 0 < 2 := oA.mem_nhds hy
  rcases lt_or_gt_of_ne hy1 with h | h
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hn, (isOpen_lt (cont 0) continuous_const).mem_nhds h] with z hz hz'
    exact (tAB hz).trans (if_pos hz')
  · refine Ssm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hn, (isOpen_lt continuous_const (cont 0)).mem_nhds h] with z hz hz'
    exact (tAB hz).trans (if_neg (not_lt.2 (le_of_lt hz')))
theorem smBA : ContDiffOn ℝ ∞ (B.symm.trans A) (B.symm.trans A).source := by
  rw [srcBA]
  rintro y ⟨hy, hy1⟩
  apply ContDiffAt.contDiffWithinAt
  have hn : ∀ᶠ z in nhds y, -1 < z 0 ∧ z 0 < 1 := oB.mem_nhds hy
  rcases lt_or_gt_of_ne hy1 with h | h
  · refine Tsm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hn, (isOpen_lt (cont 0) continuous_const).mem_nhds h] with z hz hz'
    exact (tBA hz).trans (if_neg (not_le.2 hz'))
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hn, (isOpen_lt continuous_const (cont 0)).mem_nhds h] with z hz hz'
    exact (tBA hz).trans (if_pos (le_of_lt hz'))
theorem smself (e : PartialEquiv N E) : ContDiffOn ℝ ∞ (e.symm.trans e) (e.symm.trans e).source := by
  refine contDiffOn_id.congr ?_
  intro y hy
  exact e.right_inv hy.1
theorem srcself (e : PartialEquiv N E) : (e.symm.trans e).source = e.target := by
  ext y; constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, e.map_target h⟩

theorem smAll : ∀ e ∈ ({A, B} : Set (PartialEquiv N E)), ∀ e' ∈ ({A, B} : Set (PartialEquiv N E)),
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
  rintro e (rfl | rfl) e' (rfl | rfl)
  · exact smself _
  · exact smAB
  · exact smBA
  · exact smself _

open Classical in
noncomputable def core : ChartedSpaceCore E N where
  atlas := {A, B}
  chartAt p := if p.val 0 = 0 then B else A
  mem_chart_source p := by
    split_ifs with h
    · show p.val 0 ≠ 1
      rw [h]; norm_num
    · exact h
  chart_mem_atlas p := by split_ifs <;> simp
  open_source := by
    rintro e e' (rfl | rfl) (rfl | rfl)
    · rw [srcself]; exact oA
    · rw [srcAB]; exact oA.inter (one 1)
    · rw [srcBA]; exact oB.inter (one 0)
    · rw [srcself]; exact oB
  continuousOn_toFun e e' he he' := (smAll e he e' he').continuousOn

noncomputable instance : TopologicalSpace N := core.toTopologicalSpace
noncomputable instance : ChartedSpace E N := core.toChartedSpace

noncomputable def A' : OpenPartialHomeomorph N E := core.openPartialHomeomorph A (Or.inl rfl)
noncomputable def B' : OpenPartialHomeomorph N E := core.openPartialHomeomorph B (Or.inr rfl)

theorem atlas_cases {e : OpenPartialHomeomorph N E} (he : e ∈ atlas E N) :
    ∃ e0 ∈ ({A, B} : Set (PartialEquiv N E)), e.toPartialEquiv = e0 := by
  obtain ⟨s, ⟨e0, rfl⟩, hs⟩ := he
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨h, rfl⟩ := hs
  exact ⟨e0, h, rfl⟩

instance : IsManifold (𝓡 2) ∞ N := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨e0, h0, h1⟩ := atlas_cases he
  obtain ⟨e0', h0', h1'⟩ := atlas_cases he'
  have := smAll e0 h0 e0' h0'
  rw [← h1, ← h1'] at this
  simpa using this

theorem chA {p : N} (h : p.val 0 ≠ 0) : chartAt E p = A' := by
  have : core.chartAt p = A := if_neg h
  show core.openPartialHomeomorph (core.chartAt p) _ = _
  unfold A'
  congr
theorem chB {p : N} (h : p.val 0 = 0) : chartAt E p = B' := by
  have : core.chartAt p = B := if_pos h
  show core.openPartialHomeomorph (core.chartAt p) _ = _
  unfold B'
  congr

theorem sep (e : OpenPartialHomeomorph N E) {p q : N} (hp : p ∈ e.source) (hq : q ∈ e.source)
    (h : p ≠ q) : ∃ u v : Set N, IsOpen u ∧ IsOpen v ∧ p ∈ u ∧ q ∈ v ∧ Disjoint u v := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := t2_separation (e.injOn.ne hp hq h)
  refine ⟨_, _, e.isOpen_inter_preimage hu, e.isOpen_inter_preimage hv, ⟨hp, h1⟩, ⟨hq, h2⟩, ?_⟩
  rw [Set.disjoint_left] at h3 ⊢
  exact fun x hx hx' => h3 hx.2 hx'.2

theorem sep2 {p q : N} (hp : p.val 0 = 0) (hq : q.val 0 = 1) :
    ∃ u v : Set N, IsOpen u ∧ IsOpen v ∧ p ∈ u ∧ q ∈ v ∧ Disjoint u v := by
  refine ⟨_, _, B'.isOpen_inter_preimage (s := {y | -(1/2) < y 0 ∧ y 0 < 1/2})
      ((isOpen_lt continuous_const (cont 0)).inter (isOpen_lt (cont 0) continuous_const)),
    A'.isOpen_inter_preimage (s := {y | 1/2 < y 0 ∧ y 0 < 3/2})
      ((isOpen_lt continuous_const (cont 0)).inter (isOpen_lt (cont 0) continuous_const)),
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · show p.val 0 ≠ 1
    rw [hp]; norm_num
  · show -(1/2) < fB p 0 ∧ fB p 0 < 1/2
    rw [fB, if_pos (by rw [hp]; norm_num), hp]; norm_num
  · show q.val 0 ≠ 0
    rw [hq]; norm_num
  · show 1/2 < q.val 0 ∧ q.val 0 < 3/2
    rw [hq]; norm_num
  · rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨_, hx'⟩
    change -(1/2) < fB x 0 ∧ fB x 0 < 1/2 at hx
    change 1/2 < x.val 0 ∧ x.val 0 < 3/2 at hx'
    unfold fB at hx
    split_ifs at hx
    · linarith [hx.2, hx'.1]
    · rw [S0] at hx; linarith [hx.1, hx'.2]

instance : T2Space N := by
  constructor
  intro p q h
  by_cases hp : p.val 0 = 0
  · by_cases hq : q.val 0 = 1
    · exact sep2 hp hq
    · exact sep B' (show p.val 0 ≠ 1 by rw [hp]; norm_num) hq h
  · by_cases hq : q.val 0 = 0
    · by_cases hp1 : p.val 0 = 1
      · obtain ⟨u, v, a, b, c, d, e⟩ := sep2 hq hp1
        exact ⟨v, u, b, a, d, c, e.symm⟩
      · exact sep B' hp1 (show q.val 0 ≠ 1 by rw [hq]; norm_num) h
    · exact sep A' hp hq h

noncomputable def a : N := c !₂[1, 0]
noncomputable def b : N := c !₂[0, 0]
theorem a0 : a.val 0 = 1 := by unfold a; rw [c_val] <;> simp
theorem b0 : b.val 0 = 0 := by unfold b; rw [c_val] <;> simp

instance : SecondCountableTopology N := by
  apply ChartedSpace.secondCountable_of_countable_cover E (s := {a, b})
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hp : p.val 0 = 0
    · refine ⟨b, Or.inr rfl, ?_⟩
      rw [chB b0]
      show p.val 0 ≠ 1
      rw [hp]; norm_num
    · refine ⟨a, Or.inl rfl, ?_⟩
      rw [chA (by rw [a0]; norm_num)]
      exact hp
  · exact (Set.toFinite _).countable

abbrev M := N ⊕ E

noncomputable instance : Monoid M where
  mul x y := match x, y with
    | .inl x, _ => .inl x
    | .inr _, .inl y => .inl y
    | .inr g, .inr h => .inr (g + h)
  one := .inr 0
  mul_assoc := by
    rintro (x | x) (y | y) (z | z)
    all_goals first | rfl | exact congrArg Sum.inr (add_assoc x y z)
  one_mul := by
    rintro (x | x)
    · rfl
    · exact congrArg Sum.inr (zero_add x)
  mul_one := by
    rintro (x | x)
    · rfl
    · exact congrArg Sum.inr (add_zero x)

noncomputable def gr : M → E := Sum.elim (fun _ => 0) id

theorem grsm : ContMDiff (𝓡 2) (𝓡 2) ∞ gr := ContMDiff.sumElim contMDiff_const contMDiff_id

theorem mulsm : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ (fun p : M × M => p.1 * p.2) := by
  have ol : IsOpen (Set.range (Sum.inl : N → M)) := isOpen_range_inl
  have or' : IsOpen (Set.range (Sum.inr : E → M)) := isOpen_range_inr
  rintro ⟨x | x, y⟩
  · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [(ol.preimage continuous_fst).mem_nhds ⟨x, rfl⟩]
    rintro ⟨_, q⟩ ⟨z, rfl⟩
    rfl
  · rcases y with y | y
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(or'.preimage continuous_fst).mem_nhds ⟨x, rfl⟩,
        (ol.preimage continuous_snd).mem_nhds ⟨y, rfl⟩]
      rintro ⟨_, _⟩ ⟨z, rfl⟩ ⟨w, rfl⟩
      rfl
    · have h : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞
          (fun p : M × M => (Sum.inr (gr p.1 + gr p.2) : M)) :=
        ContMDiff.inr.comp ((grsm.comp contMDiff_fst).add (grsm.comp contMDiff_snd))
      refine h.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(or'.preimage continuous_fst).mem_nhds ⟨x, rfl⟩,
        (or'.preimage continuous_snd).mem_nhds ⟨y, rfl⟩]
      rintro ⟨_, _⟩ ⟨z, rfl⟩ ⟨w, rfl⟩
      rfl

def dt (v w : E) : ℝ := v 0 * w 1 - v 1 * w 0

theorem dt_ne (L K : E →L[ℝ] E) (h : ∀ v, K (L v) = v) (bs : Module.Basis (Fin 2) ℝ E) :
    dt (L (bs 0)) (L (bs 1)) ≠ 0 := by
  intro h0
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h1 : e.det (fun i => L (bs i)) = dt (L (bs 0)) (L (bs 1)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [e, Module.Basis.toMatrix_apply, dt]
    ring
  have h2 : e.det (fun i => L (bs i)) = LinearMap.det (L : E →ₗ[ℝ] E) * e.det bs :=
    e.det_comp (L : E →ₗ[ℝ] E) bs
  have h3 : LinearMap.det (K : E →ₗ[ℝ] E) * LinearMap.det (L : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_comp]
    have : (K : E →ₗ[ℝ] E) ∘ₗ (L : E →ₗ[ℝ] E) = LinearMap.id := LinearMap.ext h
    rw [this, LinearMap.det_id]
  rw [h1, h0] at h2
  rcases mul_eq_zero.1 h2.symm with h4 | h4
  · rw [h4] at h3; simp at h3
  · exact (e.isUnit_det bs).ne_zero h4

theorem contD (s : ContMDiffSection (𝓡 2) E ∞ (TangentSpace (𝓡 2) : M → Type)) (m : M) :
    ContinuousOn (fun z => tangentCoordChange (𝓡 2) z m z (s z)) (chartAt E m).source := by
  have h1 : Continuous (fun z => (⟨z, s z⟩ : TangentBundle (𝓡 2) M)) := s.contMDiff.continuous
  have h2 := (trivializationAt E (TangentSpace (𝓡 2) : M → Type) m).continuousOn
  have h3 := continuous_snd.comp_continuousOn (h2.comp h1.continuousOn (s := (chartAt E m).source)
    (fun z hz => by simpa [Bundle.Trivialization.mem_source] using hz))
  exact h3

noncomputable def R : E →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := fun v => !₂[v 0, - v 1]
    map_add' := fun v w => ext2 (by simp) (by simp; ring)
    map_smul' := fun r v => ext2 (by simp) (by simp) }
theorem R0 (v : E) : R v 0 = v 0 := by simp [R]
theorem R1 (v : E) : R v 1 = - v 1 := by simp [R]
theorem dS (y : E) : HasFDerivAt S R y := by
  have : S = fun y => R y + !₂[-2, 0] := by
    funext y
    exact ext2 (by simp [S0, R0]; ring) (by simp [S1, R1])
  rw [this]
  exact R.hasFDerivAt.add_const _

theorem tcc {y : E} (hy : 0 < y 0 ∧ y 0 < 2) (L : E →L[ℝ] E)
    (h : HasFDerivAt (fun z => B (A.symm z)) L y) :
    tangentCoordChange (𝓡 2) (Sum.inl a : M) (Sum.inl b) (Sum.inl (c y)) = L := by
  have ha := chA (p := a) (by rw [a0]; norm_num)
  have hb := chB b0
  rw [tangentCoordChange_def]
  simp only [extChartAt, ChartedSpace.sum_chartAt_inl, ha, hb]
  have e1 : ((A'.lift_openEmbedding (Topology.IsOpenEmbedding.inl (Y := E))).extend (𝓡 2))
      (Sum.inl (c y)) = y := by
    simp [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact c_val hy.1.le hy.2
  rw [e1]
  have e2 : (((B'.lift_openEmbedding (Topology.IsOpenEmbedding.inl (Y := E))).extend (𝓡 2)) ∘
      ((A'.lift_openEmbedding (Topology.IsOpenEmbedding.inl (Y := E))).extend (𝓡 2)).symm)
      = fun z => B (A.symm z) := by
    funext z
    simp
    exact Sum.inl_injective.extend_apply _ _ _
  rw [e2]
  simpa using h.fderiv

theorem same_sign {K : Set M} (hK : IsPreconnected K) {f : M → ℝ} (hf : ContinuousOn f K)
    (h0 : ∀ z ∈ K, f z ≠ 0) {p q : M} (hp : p ∈ K) (hq : q ∈ K) : 0 < f p * f q := by
  by_contra h
  have hi := (hK.image f hf).ordConnected
  have key : (0:ℝ) ∈ f '' K := by
    rcases lt_or_gt_of_ne (h0 p hp) with h1 | h1 <;> rcases lt_or_gt_of_ne (h0 q hq) with h2 | h2
    · exact absurd (mul_pos_of_neg_of_neg h1 h2) h
    · exact hi.out ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨h1.le, h2.le⟩
    · exact hi.out ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩ ⟨h2.le, h1.le⟩
    · exact absurd (mul_pos h1 h2) h
  obtain ⟨z, hz, hz'⟩ := key
  exact h0 z hz hz'

theorem conn (e : OpenPartialHomeomorph N E) (h : Convex ℝ e.target) :
    IsPreconnected ((Sum.inl : N → M) '' e.source) := by
  rw [← e.symm_image_target_eq_source]
  exact (h.isPreconnected.image _ e.continuousOn_symm).image _ continuous_inl.continuousOn

theorem cvx (r s : ℝ) : Convex ℝ {y : E | r < y 0 ∧ y 0 < s} := by
  have := (convex_Ioo r s).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E →L[ℝ] ℝ).toLinearMap
  exact this

theorem notpar : ¬ OMA.S_mo_435410.Parallelizable 2 (𝓡 2) (M := M) := by
  rintro ⟨fr, hfr⟩
  let D : M → M → ℝ := fun m z => dt (tangentCoordChange (𝓡 2) z m z (fr 0 z))
    (tangentCoordChange (𝓡 2) z m z (fr 1 z))
  have hc : ∀ m, ContinuousOn (D m) (chartAt E m).source := by
    intro m
    have h0 := contD (fr 0) m
    have h1 := contD (fr 1) m
    exact (((cont 0).comp_continuousOn h0).mul ((cont 1).comp_continuousOn h1)).sub
      (((cont 1).comp_continuousOn h0).mul ((cont 0).comp_continuousOn h1))
  have hn : ∀ m, ∀ z ∈ (chartAt E m).source, D m z ≠ 0 := by
    intro m z hz
    obtain ⟨bs, hbs⟩ := hfr z
    show dt (tangentCoordChange (𝓡 2) z m z (fr 0 z)) (tangentCoordChange (𝓡 2) z m z (fr 1 z)) ≠ 0
    rw [hbs 0, hbs 1]
    refine dt_ne _ (tangentCoordChange (𝓡 2) m z z) ?_ bs
    intro v
    have hz1 : z ∈ (extChartAt (𝓡 2) z).source := mem_extChartAt_source z
    have hz2 : z ∈ (extChartAt (𝓡 2) m).source := by rwa [extChartAt_source]
    rw [tangentCoordChange_comp ⟨⟨hz1, hz2⟩, hz1⟩, tangentCoordChange_self hz1]
  have ha := chA (p := a) (by rw [a0]; norm_num)
  have hb := chB b0
  have sa : (chartAt E (Sum.inl a : M)).source = Sum.inl '' A'.source := by
    rw [ChartedSpace.sum_chartAt_inl, ha]; rfl
  have sb : (chartAt E (Sum.inl b : M)).source = Sum.inl '' B'.source := by
    rw [ChartedSpace.sum_chartAt_inl, hb]; rfl
  have ca := conn A' (cvx 0 2)
  have cb := conn B' (cvx (-1) 1)
  rw [← sa] at ca
  rw [← sb] at cb
  have mA : ∀ y : E, 0 < y 0 ∧ y 0 < 2 →
      (Sum.inl (c y) : M) ∈ (chartAt E (Sum.inl a : M)).source := by
    intro y hy
    rw [sa]; exact ⟨_, A.map_target hy, rfl⟩
  have mB : ∀ y : E, 0 < y 0 ∧ y 0 < 2 → y 0 ≠ 1 →
      (Sum.inl (c y) : M) ∈ (chartAt E (Sum.inl b : M)).source := by
    intro y hy h1
    rw [sb]; refine ⟨_, ?_, rfl⟩
    show (c y).val 0 ≠ 1
    rwa [c_val hy.1.le hy.2]
  have tr : ∀ y : E, 0 < y 0 ∧ y 0 < 2 → y 0 ≠ 1 → ∀ v,
      tangentCoordChange (𝓡 2) (Sum.inl a : M) (Sum.inl b) (Sum.inl (c y))
        (tangentCoordChange (𝓡 2) (Sum.inl (c y)) (Sum.inl a : M) (Sum.inl (c y)) v) =
      tangentCoordChange (𝓡 2) (Sum.inl (c y)) (Sum.inl b : M) (Sum.inl (c y)) v := by
    intro y hy h1 v
    apply tangentCoordChange_comp
    refine ⟨⟨mem_extChartAt_source _, ?_⟩, ?_⟩
    · rw [extChartAt_source]; exact mA y hy
    · rw [extChartAt_source]; exact mB y hy h1
  let p : E := !₂[1/2, 0]
  let q : E := !₂[3/2, 0]
  have p0 : p 0 = 1/2 := by simp [p]
  have q0 : q 0 = 3/2 := by simp [q]
  have hp : 0 < p 0 ∧ p 0 < 2 := by rw [p0]; norm_num
  have hq : 0 < q 0 ∧ q 0 < 2 := by rw [q0]; norm_num
  have hp1 : p 0 ≠ 1 := by rw [p0]; norm_num
  have hq1 : q 0 ≠ 1 := by rw [q0]; norm_num
  have Lp := tcc hp (ContinuousLinearMap.id ℝ E) (by
    refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
    filter_upwards [oA.mem_nhds hp, (isOpen_lt (cont 0) continuous_const).mem_nhds
      (show p 0 < 1 by rw [p0]; norm_num)] with z hz hz'
    exact (tAB hz).trans (if_pos hz'))
  have Lq := tcc hq R (by
    refine (dS q).congr_of_eventuallyEq ?_
    filter_upwards [oA.mem_nhds hq, (isOpen_lt continuous_const (cont 0)).mem_nhds
      (show 1 < q 0 by rw [q0]; norm_num)] with z hz hz'
    exact (tAB hz).trans (if_neg (not_lt.2 (le_of_lt hz'))))
  have e1 : D (Sum.inl b) (Sum.inl (c p)) = D (Sum.inl a) (Sum.inl (c p)) := by
    exact congrArg₂ dt ((tr p hp hp1 (fr 0 (Sum.inl (c p)))).symm.trans (DFunLike.congr_fun Lp _))
      ((tr p hp hp1 (fr 1 (Sum.inl (c p)))).symm.trans (DFunLike.congr_fun Lp _))
  have e2 : D (Sum.inl b) (Sum.inl (c q)) = - D (Sum.inl a) (Sum.inl (c q)) := by
    have dR : ∀ v w : E, dt (R v) (R w) = - dt v w := by
      intro v w
      simp only [dt, R0, R1]; ring
    exact (congrArg₂ dt
      ((tr q hq hq1 (fr 0 (Sum.inl (c q)))).symm.trans (DFunLike.congr_fun Lq _))
      ((tr q hq hq1 (fr 1 (Sum.inl (c q)))).symm.trans (DFunLike.congr_fun Lq _))).trans (dR _ _)
  have s1 := same_sign ca (hc _) (hn _) (mA p hp) (mA q hq)
  have s2 := same_sign cb (hc _) (hn _) (mB p hp hp1) (mB q hq hq1)
  rw [e1, e2] at s2
  linarith

end MoebP

theorem OMA.solution : type_of% @OMA.S_mo_435410.main := by
  exact Or.inl ⟨2, MoebP.M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, MoebP.mulsm, MoebP.notpar⟩
