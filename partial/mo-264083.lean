import OMAStatements.S_mo_264083
import Mathlib
-- ID: mo-264083
-- UTC: 2026-12-25T22:02:35Z
-- SHA: 9ec0e1883c9abfded37cff55df65a64ae24d42fc
-- Model: unknown
-- Remains to find a variation with positive first variation on all flat planes.
open OMA.S_mo_264083 Set
open scoped ContDiff

theorem OMA.partial_1 {n : ℕ} {g h : ChartPair n} (hg : SphereMetric g) (hh : SphereMetric h) :
    let p : unitInterval → ChartPair n := fun t c x =>
      (1 - (t : ℝ)) • g c x + (t : ℝ) • h c x
    p 0 = g ∧ SmoothTopologyPath p ∧ ∀ t, SphereMetric (p t) := by
  intro p
  refine ⟨by funext c x; simp [p], ?_, ?_⟩
  · intro c i j k
    let f := fun x => g c x i j
    let q := fun x => h c x i j
    have hf : ContDiff ℝ k f := contDiff_infty.mp (hg.1 c i j) k
    have hq : ContDiff ℝ k q := contDiff_infty.mp (hh.1 c i j) k
    have hf' := (hf.continuous_iteratedFDeriv le_rfl).comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × Point n → Point n))
    have hq' := (hq.continuous_iteratedFDeriv le_rfl).comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × Point n → Point n))
    have ht : Continuous (fun z : unitInterval × Point n => (z.1 : ℝ)) := by fun_prop
    apply ((((continuous_const (y := (1 : ℝ))).sub ht).smul hf').add (ht.smul hq')).congr
    intro z
    change _ = iteratedFDeriv ℝ k ((1 - (z.1 : ℝ)) • f + (z.1 : ℝ) • q) z.2
    have ha : ContDiff ℝ k ((1 - (z.1 : ℝ)) • f) := hf.const_smul (1 - (z.1 : ℝ))
    have hb : ContDiff ℝ k ((z.1 : ℝ) • q) := hq.const_smul (z.1 : ℝ)
    rw [iteratedFDeriv_add_apply ha.contDiffAt hb.contDiffAt,
      iteratedFDeriv_const_smul_apply hf.contDiffAt, iteratedFDeriv_const_smul_apply hq.contDiffAt]
    rfl
  · intro t
    refine ⟨fun c i j => ((hg.1 c i j).const_smul (1 - (t : ℝ))).add
      ((hh.1 c i j).const_smul (t : ℝ)), ?_, ?_⟩
    · intro c x
      rcases t.2.1.eq_or_lt with ht | ht
      · simpa [p, ← ht] using hg.2.1 c x
      rcases t.2.2.eq_or_lt with hu | hu
      · simpa [p, hu] using hh.2.1 c x
      exact ((hg.2.1 c x).smul (sub_pos.mpr hu)).add ((hh.2.1 c x).smul ht)
    · intro x hx i j
      simp only [p, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hg.2.2 x hx i j, hh.2.2 x hx i j, Finset.mul_sum, add_mul, Finset.sum_add_distrib,
        mul_assoc]

theorem OMA.partial_2 {n : ℕ} {g : ChartPair n} (hg : CurvatureSign g false)
    (p : unitInterval → ChartPair n) (hp : p 0 = g) (hs : SmoothTopologyPath p)
    (hm : ∀ t, SphereMetric (p t))
    {K : Type} [TopologicalSpace K] [CompactSpace K]
    (F D : unitInterval × K → ℝ) (hf : Continuous F) (hd : Continuous D)
    (h0 : ∀ z, 0 ≤ F (0,z))
    (hD : ∀ t z, F (t,z) = F (0,z) + (t : ℝ) * D (t,z))
    (hflat : ∀ z, F (0,z) = 0 → 0 < D (0,z))
    (htest : ∀ t, (∀ z, 0 < F (t,z)) → CurvatureSign (p t) true) :
    ∃ path : unitInterval → ChartPair n,
      path 0 = g ∧ SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      CurvatureSign (path 1) true := by
  let W := {x | 0 < F x} ∪ {x | 0 < D x}
  have hw : IsOpen W := (isOpen_lt continuous_const hf).union (isOpen_lt continuous_const hd)
  have hsub : ({0} : Set unitInterval) ×ˢ (univ : Set K) ⊆ W := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact (h0 z).eq_or_lt.elim (fun h => Or.inr (hflat z h.symm)) Or.inl
  obtain ⟨u,v,hu,_,hu0,hv,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hw hsub
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hu 0 (hu0 rfl)
  let a := min (ε / 2) 1
  have ha : 0 < a := by unfold a; positivity
  have hae : a < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let r : unitInterval → unitInterval := fun t =>
    ⟨a * t, mul_nonneg ha.le t.2.1, mul_le_one₀ (min_le_right _ _) t.2.1 t.2.2⟩
  have hr : Continuous r := by unfold r; fun_prop
  have hpos (t : unitInterval) (ht : 0 < (t : ℝ)) : CurvatureSign (p (r t)) true := by
    apply htest
    intro z
    have hmem : r t ∈ u := by
      apply he
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show ((0 : unitInterval) : ℝ) = 0 from rfl,
        sub_zero, abs_of_nonneg (r t).2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le t.2.2) hae
    rcases hprod (show (r t,z) ∈ u ×ˢ v from ⟨hmem,hv (mem_univ _)⟩) with h | h
    · exact h
    · rw [hD]
      exact add_pos_of_nonneg_of_pos (h0 z) (mul_pos (mul_pos ha ht) h)
  have hr0 : r 0 = 0 := by ext; simp [r]
  refine ⟨p ∘ r, by simp [hr0,hp], ?_, ?_, hpos 1 (by simp)⟩
  · intro c i j k
    exact (hs c i j k).comp ((hr.comp continuous_fst).prodMk continuous_snd)
  · intro t
    refine ⟨hm _, ?_⟩
    rcases t.2.1.eq_or_lt with h | h
    · have ht : t = 0 := Subtype.ext h.symm
      simpa [ht,hr0,hp] using hg
    intro c x u' v' hi
    exact le_of_lt (show 0 < sectionalNumerator (p (r t) c) x u' v' from hpos t h c x u' v' hi)
