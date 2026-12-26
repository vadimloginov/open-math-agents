import OMAStatements.S_mo_280797
import Mathlib

-- ID: mo-280797
-- UTC: 2026-12-26T09:48:39Z
-- SHA: 84c226423ddd826af5e2628977771286bbab725e
-- Model: GPT-6
-- The missing step is concavity along geodesics crossing the seam of the double.
open Filter Topology OMA.S_mo_280797
universe u

variable {n m : ℕ} {lam : ℝ} {Y : ℕ → Type u} [∀ i, MetricSpace (Y i)]
  {X : Type u} [MetricSpace X] {q : ∀ i, Y i} {p : X} {h : ∀ i, Y i → X}
  {fi : ∀ i, Y i → ℝ} {f : X → ℝ}

theorem OMA.partial_1 (gh : PointedGHApprox q p h) (x : X) :
    ∃ a : ∀ i, Y i, (∃ R : ℝ, ∀ i, dist (a i) (q i) ≤ R) ∧
      Tendsto (fun i => h i (a i)) atTop (𝓝 x) := by
  let R := dist x p + 1
  have hr : 0 < R := by unfold R; positivity
  let S (i : ℕ) := (fun z => dist (h i z) x) '' Metric.closedBall (q i) (R+1)
  have hn (i : ℕ) : (S i).Nonempty :=
    ⟨_, q i, Metric.mem_closedBall_self (by linarith), rfl⟩
  have aux (i : ℕ) : ∃ z : Y i, dist z (q i) ≤ R+1 ∧
      dist (h i z) x < sInf (S i) + 1 / ((i : ℝ)+1) := by
    obtain ⟨_, ⟨z,hz,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (hn i)
      (lt_add_of_pos_right _ (show (0:ℝ) < 1 / ((i : ℝ)+1) by positivity))
    exact ⟨z,hz,hlt⟩
  choose a ha hb using aux
  refine ⟨a, ⟨_,ha⟩, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [gh.2 R hr (min 1 (ε/2)) (by positivity),
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with i hi hi'
  obtain ⟨z,hz,hzx⟩ := hi.2 x (by unfold R; linarith)
  have bb : BddBelow (S i) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w,_,rfl⟩
    exact dist_nonneg
  have hz' : dist (h i z) x ∈ S i :=
    ⟨z, Metric.mem_closedBall.mpr (hz.trans (add_le_add_right (min_le_left _ _) _)), rfl⟩
  change 1 / ((i : ℝ)+1) < ε/2 at hi'
  exact (hb i).trans (by linarith [csInf_le bb hz', min_le_right (1:ℝ) (ε/2)])

theorem OMA.partial_2 (gh : PointedGHApprox q p h)
    {a b : ∀ i, Y i} (ha : ∃ R : ℝ, ∀ i, dist (a i) (q i) ≤ R)
    (hb : ∃ R : ℝ, ∀ i, dist (b i) (q i) ≤ R) :
    Tendsto (fun i => dist (h i (a i)) (h i (b i)) - dist (a i) (b i)) atTop (𝓝 0) := by
  obtain ⟨R,ha⟩ := ha
  obtain ⟨S,hb⟩ := hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [gh.2 (max 1 (max R S)) (by positivity) ε he] with i hi
  rw [Real.dist_eq, sub_zero]
  exact hi.1 _ _ ((ha i).trans (le_max_of_le_right (le_max_left _ _)))
    ((hb i).trans (le_max_of_le_right (le_max_right _ _)))

theorem OMA.partial_3 (hx : IsAlexandrov m X) {L r t : ℝ} {γ : ℝ → X}
    (hg : IsGeod dist L γ) (ht : 0 ≤ t) (htr : t < r) (hr : r < L)
    {w : ℕ → X}
    (h0 : Tendsto (fun i => dist (w i) (γ 0)) atTop (𝓝 t))
    (h1 : Tendsto (fun i => dist (w i) (γ r)) atTop (𝓝 (r-t))) :
    Tendsto w atTop (𝓝 (γ t)) := by
  have seg : IsGeod dist (L-t) (fun s => γ (t+s)) := by
    intro a ha b hb
    rcases ha with ⟨ha,hA⟩
    rcases hb with ⟨hb,hB⟩
    rw [hg _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩,
      show t+a-(t+b) = a-b by ring]
  have hL : dist (γ 0) (γ L) = L := by
    rw [hg _ ⟨le_rfl,by linarith⟩ _ ⟨by linarith,le_rfl⟩, zero_sub,abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ L)]
  have hs := Real.sinh_pos_iff.mpr (sub_pos.mpr hr)
  have hs' := Real.sinh_pos_iff.mpr (sub_pos.mpr htr)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hε := Real.one_lt_cosh.mpr he.ne'
  have lim := ((Real.continuous_cosh.tendsto _ |>.comp h1).mul_const (Real.sinh (L-t))).sub
    ((Real.continuous_cosh.tendsto _ |>.comp
      (h0.const_sub L)).mul_const (Real.sinh (r-t)))
  have eq : Real.cosh (r-t) * Real.sinh (L-t) -
      Real.cosh (L-t) * Real.sinh (r-t) = Real.sinh (L-r) := by
    conv => rhs; rw [show L-r = (L-t)-(r-t) by ring, Real.sinh_sub]
    ring
  rw [eq] at lim
  filter_upwards [lim.eventually (gt_mem_nhds
    (show Real.sinh (L-r) < Real.cosh ε * Real.sinh (L-r) by nlinarith)),
    h0.eventually (gt_mem_nhds (show t < L by linarith))] with i hi hi0
  change dist (w i) (γ 0) < L at hi0
  change Real.cosh (dist (w i) (γ r)) * Real.sinh (L-t) -
    Real.cosh (L-dist (w i) (γ 0)) * Real.sinh (r-t) < _ at hi
  have cmp := hx.2.2.2 (w i) _ _ (by linarith : 0 ≤ L-t) seg (r-t)
    ⟨by linarith, by linarith⟩
  rw [add_zero, add_sub_cancel, add_sub_cancel, show L-t-(r-t) = L-r by ring] at cmp
  have lower : Real.cosh (L-dist (w i) (γ 0)) ≤ Real.cosh (dist (w i) (γ L)) := by
    rw [Real.cosh_le_cosh, abs_of_pos (sub_pos.mpr hi0), abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_left (γ 0) (γ L) (w i), dist_comm (γ 0) (w i),
      dist_comm (γ L) (w i)]
  have lt : Real.cosh (dist (w i) (γ t)) < Real.cosh ε := by
    apply lt_of_mul_lt_mul_right _ hs.le
    linarith [mul_le_mul_of_nonneg_right lower hs'.le]
  simpa [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos he] using lt

variable (gh : PointedGHApprox q p h)
  (conv : ∀ (a : ∀ i, Y i) (x : X),
        (∃ R : ℝ, ∀ i, dist (a i) (q i) ≤ R) →
        Tendsto (fun i => h i (a i)) atTop (𝓝 x) →
        Tendsto (fun i => fi i (a i)) atTop (𝓝 (f x)))
include gh conv

theorem OMA.partial_4 (lip : ∀ i, LipschitzWith 1 (fi i)) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨a,ha,ta⟩ := OMA.partial_1 gh x
  obtain ⟨b,hb,tb⟩ := OMA.partial_1 gh y
  have td := (ta.dist tb).sub (OMA.partial_2 gh ha hb)
  simp only [sub_sub_cancel, sub_zero] at td
  exact le_of_tendsto_of_tendsto ((conv a x ha ta).dist (conv b y hb tb))
    (td.const_mul (↑(1 : NNReal) : ℝ)) (Eventually.of_forall fun i =>
      (lip i).dist_le_mul _ _)

set_option maxHeartbeats 800000 in
theorem OMA.partial_5 (hy : ∀ i, IsAlexandrov n (Y i)) (hx : IsAlexandrov m X)
    (lip : ∀ i, LipschitzWith 1 (fi i)) (hc : ∀ i, IsLambdaConcave n lam (fi i)) :
    ConcaveAlongGeodesics dist lam f := by
  intro L γ hg
  let F := fun t => f (γ t) - lam * t ^ 2 / 2
  change ConcaveOn ℝ (Set.Icc (0:ℝ) L) F
  apply concaveOn_of_slope_anti_adjacent (convex_Icc _ _)
  intro x y z hx0 hz hxy hyz
  have x0 := hx0.1
  have zL := hz.2
  have interior (v : ℝ) (hv : y < v) (hvL : v < L) :
      (F v - F y) / (v-y) ≤ (F y - F x) / (y-x) := by
    obtain ⟨r,hvr,hr⟩ := exists_between hvL
    have r0 : 0 < r := by linarith
    obtain ⟨a,⟨A,ha⟩,ta⟩ := OMA.partial_1 gh (γ 0)
    obtain ⟨b,⟨B,hb⟩,tb⟩ := OMA.partial_1 gh (γ r)
    let D (i : ℕ) := dist (a i) (b i)
    have td : Tendsto D atTop (𝓝 r) := by
      have aux := (ta.dist tb).sub (OMA.partial_2 gh ⟨A,ha⟩ ⟨B,hb⟩)
      rw [hg _ ⟨le_rfl,by linarith⟩ _ ⟨r0.le,hr.le⟩, zero_sub, abs_neg,
        abs_of_pos r0] at aux
      simpa only [sub_sub_cancel, sub_zero] using aux
    choose g gg ga gb using fun i => (hy i).2.2.1 (a i) (b i)
    have cc (i : ℕ) : ConcaveOn ℝ (Set.Icc (0:ℝ) (D i))
        (fun t => fi i (g i t) - lam * t ^ 2 / 2) := by
      by_cases e : {u : Y i | IsBoundaryPoint n (Y i) dist u} = ∅
      · exact (hc i).1 e _ _ (gg i)
      · apply (hc i).2 (Set.nonempty_iff_ne_empty.mpr e) (D i) (fun t => (g i t, false))
        intro s hs t ht
        simpa [doubleDist] using gg i s hs t ht
    let G (t : ℝ) (i : ℕ) := fi i (g i t) - lam * t ^ 2 / 2
    have tg (t : ℝ) (ht : 0 ≤ t) (htr : t < r) : Tendsto (G t) atTop (𝓝 (F t)) := by
      let w : ∀ i, Y i := fun i => g i (min t (D i))
      have hw0 (i : ℕ) : dist (w i) (a i) = min t (D i) := by
        have hD : 0 ≤ D i := dist_nonneg
        have aux := gg i (min t (D i)) ⟨le_min ht hD,min_le_right _ _⟩ 0 ⟨le_rfl,hD⟩
        rw [ga, sub_zero, abs_of_nonneg (le_min ht hD)] at aux
        exact aux
      have hw : ∃ R : ℝ, ∀ i, dist (w i) (q i) ≤ R := by
        refine ⟨t+A,fun i => (dist_triangle _ (a i) _).trans ?_⟩
        rw [hw0]
        exact add_le_add (min_le_left _ _) (ha i)
      have ev := td.eventually (lt_mem_nhds htr)
      have tw0 : Tendsto (fun i => dist (h i (w i)) (h i (a i))) atTop (𝓝 t) := by
        apply tendsto_of_sub_tendsto_zero t
          (show Tendsto (fun i => dist (w i) (a i)) atTop (𝓝 t) from
            tendsto_const_nhds.congr' (ev.mono fun i hi => by simp only [hw0,min_eq_left hi.le]))
        exact OMA.partial_2 gh hw ⟨A,ha⟩
      have tw1 : Tendsto (fun i => dist (h i (w i)) (h i (b i))) atTop (𝓝 (r-t)) := by
        have aux : Tendsto (fun i => dist (w i) (b i)) atTop (𝓝 (r-t)) := by
          apply (td.sub_const t).congr'
          filter_upwards [ev] with i hi
          change t < D i at hi
          have e := gg i t ⟨ht,hi.le⟩ (D i) ⟨dist_nonneg,le_rfl⟩
          change dist (g i t) (g i (dist (a i) (b i))) = _ at e
          rw [gb, abs_of_neg (sub_neg.mpr hi)] at e
          unfold w
          rw [min_eq_left hi.le,e,neg_sub]
        exact tendsto_of_sub_tendsto_zero _ aux (OMA.partial_2 gh hw ⟨B,hb⟩)
      have replace {u : ℕ → X} {d : ℝ} {c : X} (tu : Tendsto u atTop (𝓝 c))
          (tw : Tendsto (fun i => dist (h i (w i)) (u i)) atTop (𝓝 d)) :
          Tendsto (fun i => dist (h i (w i)) c) atTop (𝓝 d) := by
        have tc := tendsto_iff_dist_tendsto_zero.mp tu
        have lo := tw.sub tc
        have up := tw.add tc
        rw [sub_zero] at lo
        rw [add_zero] at up
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo up
          (fun i => sub_le_iff_le_add.mpr (dist_triangle_right _ _ _))
          (fun i => dist_triangle _ _ _)
      have tw := OMA.partial_3 hx hg ht htr hr (replace ta tw0) (replace tb tw1)
      apply ((conv w _ hw tw).sub_const (lam * t ^ 2 / 2)).congr'
      filter_upwards [ev] with i hi
      simp only [G, w, min_eq_left hi.le]
    have tx := tg x x0 (by linarith)
    have ty := tg y (by linarith) (by linarith)
    have tv := tg v (by linarith) hvr
    apply le_of_tendsto_of_tendsto ((tv.sub ty).div_const (v-y)) ((ty.sub tx).div_const (y-x))
    filter_upwards [td.eventually (lt_mem_nhds hvr)] with i hi
    exact (cc i).slope_anti_adjacent ⟨x0,by linarith⟩ ⟨by linarith,hi.le⟩ hxy hv
  have tz : Tendsto γ (𝓝[<] z) (𝓝 (γ z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show max 0 (z-ε) < z by rw [max_lt_iff]; constructor <;> linarith))]
      with v hv hv'
    change v < z at hv
    change max 0 (z-ε) < v at hv'
    rw [max_lt_iff] at hv'
    rw [hg _ ⟨hv'.1.le,hv.le.trans zL⟩ _ hz, abs_of_neg (sub_neg.mpr hv)]
    linarith [hv'.2]
  have ti : Tendsto (fun v : ℝ => v) (𝓝[<] z) (𝓝 z) := nhdsWithin_le_nhds
  have tf : Tendsto F (𝓝[<] z) (𝓝 (F z)) :=
    (((OMA.partial_4 gh conv lip).continuous.tendsto _).comp tz).sub
      (((ti.pow 2).const_mul lam).div_const 2)
  apply le_of_tendsto ((tf.sub_const (F y)).div (ti.sub_const y) (sub_ne_zero.mpr hyz.ne'))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hyz)]
    with v hv hv'
  exact interior v hv' (lt_of_lt_of_le hv zL)

theorem OMA.partial_6 (hy : ∀ i, IsAlexandrov n (Y i)) (hx : IsAlexandrov m X)
    (lip : ∀ i, LipschitzWith 1 (fi i)) (hc : ∀ i, IsLambdaConcave n lam (fi i))
    (empty : {x : X | IsBoundaryPoint m X dist x} = ∅) :
    IsLambdaConcave m lam f := by
  refine ⟨fun _ => OMA.partial_5 gh conv hy hx lip hc, fun hB => ?_⟩
  exact False.elim (hB.ne_empty empty)
