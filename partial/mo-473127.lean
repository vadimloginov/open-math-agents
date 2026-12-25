import OMAStatements.S_mo_473127
import Mathlib
-- ID: mo-473127
-- UTC: 2026-12-25T18:59:10Z
-- SHA: 3fb11bc656c3e839192365440f5ceefac580fb8d
-- Model: GPT-6
-- The missing analytic step is propagation from the concentric half-ball
-- to the whole ball for the stated critical Sobolev coefficients.
open OMA.S_mo_473127 MeasureTheory Metric Filter
open scoped ENNReal Topology

theorem OMA.partial_1 {d : ℕ} {D B : Set (E d)} (hs : B ⊆ D)
    {A : E d → Matrix (Fin d) (Fin d) ℝ} {u : E d → ℝ}
    (hp : UniformlyPositive D A)
    (hw : ∀ i j, MemW1p D (d : ℝ≥0∞) (fun x => A x i j))
    (hu : IsWeakSolution D A u) :
    UniformlyPositive B A ∧
    (∀ i j, MemW1p B (d : ℝ≥0∞) (fun x => A x i j)) ∧ IsWeakSolution B A u := by
  have cut (f : E d → ℝ) (hf : ∀ x, x ∉ B → f x = 0) :
      (∫ x in B, f x) = ∫ x in D, f x := by
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hf).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (f := f)
        (fun x hx => hf x (mt (@hs x) hx))).symm
  have grad (f : E d → ℝ) (g : E d → Fin d → ℝ) (h : IsWeakGradient D f g) :
      IsWeakGradient B f g := by
    refine ⟨h.1.mono_set hs, fun i => (h.2.1 i).mono_set hs, ?_⟩
    intro i φ hφ
    refine (cut _ ?_).trans ((h.2.2 i φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hs⟩).trans
      (congrArg Neg.neg (cut _ ?_).symm))
    · intro x hx
      simp [partialDerivative, fderiv_of_notMem_tsupport ℝ (mt (@hφ.2.2 x) hx)]
    · intro x hx
      simp [image_eq_zero_of_notMem_tsupport (mt (@hφ.2.2 x) hx)]
  obtain ⟨c,hc,hpos⟩ := hp
  refine ⟨⟨c,hc,ae_restrict_of_ae_restrict_of_subset hs hpos⟩, ?_, ?_⟩
  · intro i j
    obtain ⟨hf,g,hg,hl⟩ := hw i j
    have hm := Measure.restrict_mono hs (le_refl (volume : Measure (E d)))
    exact ⟨hf.mono_measure hm,g,grad _ _ hg,fun k => (hl k).mono_measure hm⟩
  · obtain ⟨hl,g,hg,hlg,he⟩ := hu
    refine ⟨fun K hk h => hl K hk (h.trans hs),g,grad _ _ hg,
      fun i K hk h => hlg i K hk (h.trans hs),?_⟩
    intro φ hφ
    refine (cut _ ?_).trans (he φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hs⟩)
    intro x hx
    simp [partialDerivative, fderiv_of_notMem_tsupport ℝ (mt (@hφ.2.2 x) hx)]

theorem OMA.partial_2
    (step : ∀ (d : ℕ), 2 < d → ∀ (x : E d) (r : ℝ), 0 < r →
      ∀ (A : E d → Matrix (Fin d) (Fin d) ℝ),
        UniformlyPositive (ball x r) A →
        (∀ i j, MemW1p (ball x r) (d : ℝ≥0∞) (fun y => A y i j)) →
        ∀ u : E d → ℝ, IsWeakSolution (ball x r) A u →
          (∀ᵐ y ∂volume.restrict (ball x (r/2)), u y = 0) →
          ∀ᵐ y ∂volume.restrict (ball x r), u y = 0) :
    type_of% @OMA.S_mo_473127.main := by
  rintro d hd D ho hc A hp hw u hu ⟨V,hV,⟨a,ha⟩,hs,hz⟩
  let Z (S : Set (E d)) := ∀ᵐ y ∂volume.restrict S, u y = 0
  let P (x : E d) := ∃ S : Set (E d), IsOpen S ∧ x ∈ S ∧ Z S
  have grow (x : E d) (r : ℝ) (hr : 0 < r) (hb : ball x r ⊆ D) (hx : P x) :
      Z (ball x r) := by
    obtain ⟨S,hS,hx,hzero⟩ := hx
    obtain ⟨s,hpos,hsub⟩ := Metric.isOpen_iff.mp hS x hx
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/s) one_lt_two
    have aux (k : ℕ) (t : ℝ) (ht : 0 < t) (htb : ball x t ⊆ D)
        (hts : t < 2^k * s) : Z (ball x t) := by
      induction k generalizing t with
      | zero =>
        rw [pow_zero, one_mul] at hts
        exact ae_restrict_of_ae_restrict_of_subset
          ((ball_subset_ball hts.le).trans hsub) hzero
      | succ k ih =>
        obtain ⟨hp',hw',hu'⟩ := OMA.partial_1 htb hp hw hu
        apply step d hd x t ht A hp' hw' u hu'
        apply ih (t/2) (by positivity) ((ball_subset_ball (by linarith : t/2 ≤ t)).trans htb)
        rw [pow_succ] at hts
        linarith
    exact aux n r hr hb ((div_lt_iff₀ hpos).mp hn)
  have link (x : E d) (hx : x ∈ D) : ∀ᶠ y in 𝓝[D] x, P x ↔ P y := by
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr))] with y hy
    refine ⟨fun h => ⟨ball x r,isOpen_ball,ball_subset_ball (half_le_self hr.le) hy,
      grow x r hr hb h⟩, fun h => ?_⟩
    have hy' := mem_ball.mp hy
    refine ⟨ball y (r/2),isOpen_ball,mem_ball.mpr (by rwa [dist_comm]),
      grow y (r/2) (half_pos hr) (fun z hz => hb (mem_ball.mpr ?_)) h⟩
    linarith [dist_triangle z y x, mem_ball.mp hz]
  have allP (x : E d) (hx : x ∈ D) : P x :=
    (hc.isPreconnected.induction₂ (fun y z => P y ↔ P z) link
      (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm)
      (hs ha) hx).mp ⟨V,hV,ha,hz⟩
  choose U hU hmem hzero using (fun x : D => allP x x.2)
  obtain ⟨t,ht,htD⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
    U hU (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩)
  exact ae_restrict_of_ae_restrict_of_subset htD
    ((ae_restrict_biUnion_iff U ht _).mpr (fun i _ => hzero i))
