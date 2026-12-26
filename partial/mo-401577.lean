import OMAStatements.S_mo_401577
import Mathlib

-- ID: mo-401577
-- UTC: 2026-12-26T10:32:32Z
-- Source: 33b699cc25a311ed596efcaa42bd1d8d23c68b9a
-- Model: GPT-6

open OMA.S_mo_401577 MeasureTheory Set Metric
open scoped Topology

-- It remains to prove the estimate on nonconstant solutions on balls.
-- A constant patch propagates by connectedness using the same ball estimate.
theorem OMA.partial_1 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 < p) (hn : p < n)
    (hu : IsPHarmonicOn Ω p u) (hne : ∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y)
    (localBound : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → ball x r ⊆ Ω →
      IsPHarmonicOn (ball x r) p u →
      (∃ a ∈ ball x r, ∃ b ∈ ball x r, u a ≠ u b) →
      dimH (criticalSet (ball x r) u) ≤ ENNReal.ofReal ((n : ℝ) - 2)) :
    dimH (criticalSet Ω u) ≤ ENNReal.ofReal ((n : ℝ) - 2) := by
  let d := ENNReal.ofReal ((n : ℝ) - 2)
  have dich (x) (hx : x ∈ Ω) :
      ∃ V ∈ 𝓝 x, IsOpen V ∧
        (dimH (criticalSet V u) ≤ d ∨ ∀ a ∈ V, ∀ b ∈ V, u a = u b) := by
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho x hx
    refine ⟨ball x r, ball_mem_nhds x hr, isOpen_ball, ?_⟩
    by_cases h : ∃ a ∈ ball x r, ∃ b ∈ ball x r, u a ≠ u b
    · left
      apply localBound x hx r hr hs _ h
      refine ⟨hu.1.mono hs, hu.2.1.mono_measure (Measure.restrict_mono hs le_rfl),
        hu.2.2.1.mono_measure (Measure.restrict_mono hs le_rfl), ?_⟩
      intro φ hφ hk ht
      obtain ⟨hi, hz⟩ := hu.2.2.2 φ hφ hk (ht.trans hs)
      refine ⟨hi.mono_set hs, ?_⟩
      refine Eq.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        ho.measurableSet hs ?_).symm hz
      intro y hy
      have hy' : y ∉ tsupport φ := fun hmem => hy.2 (ht hmem)
      simp [gradient, fderiv_of_notMem_tsupport ℝ hy']
    · right
      push Not at h
      exact h
  by_contra! h
  obtain ⟨x, hx, hlarge⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨V, hv, vo, hvd | hvu⟩ := dich x hx.1
  · apply (hlarge (V ∩ criticalSet Ω u) (by rw [inter_comm]; exact inter_mem_nhdsWithin _ hv)).not_ge
    exact (dimH_mono (show V ∩ criticalSet Ω u ⊆ criticalSet V u from
      fun _ hy => ⟨hy.1, hy.2.2⟩)).trans hvd
  let W := interior {z | u z = u x}
  have hw : x ∈ W := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset hv (fun z hz => hvu z hz x (mem_of_mem_nhds hv)))
  have sub : Ω ⊆ W := by
    apply hc.subset_of_closure_inter_subset isOpen_interior ⟨x, hx.1, hw⟩
    intro y hy
    obtain ⟨U, hU, uo, hd⟩ := dich y hy.2
    obtain ⟨z, hz, hzw⟩ := mem_closure_iff.mp hy.1 U uo (mem_of_mem_nhds hU)
    rcases hd with hd | he
    · have hfull : criticalSet U u ∈ 𝓝 z := by
        filter_upwards [uo.mem_nhds hz, isOpen_interior.mem_nhds hzw] with a ha haw
        have ha' : u =ᶠ[𝓝 a] fun _ => u x := mem_interior_iff_mem_nhds.mp haw
        exact ⟨ha, ha'.gradient_eq.trans (gradient_fun_const a (u x))⟩
      rw [Real.dimH_of_mem_nhds hfull, finrank_euclideanSpace_fin] at hd
      have hpos : (0 : ℝ) < n := by linarith
      have hlt : d < (n : ENNReal) := by
        simpa [d] using (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
          (show (n : ℝ) - 2 < n by linarith)
      exact (hlt.not_ge hd).elim
    · exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hU
        (fun a ha => (he a ha z hz).trans (show u z = u x from (show W ⊆ {t | u t = u x} from interior_subset) hzw)))
  obtain ⟨a, ha, b, hb, hab⟩ := hne
  exact hab ((show u a = u x from (show W ⊆ {t | u t = u x} from interior_subset) (sub ha)).trans
    (show u b = u x from (show W ⊆ {t | u t = u x} from interior_subset) (sub hb)).symm)
