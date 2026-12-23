import OMAStatements.S_mo_501686
import Mathlib
-- ID: mo-501686
-- UTC: 2026-12-23T11:39:12Z
-- SHA: 2e3f38d40459fe6d5ca6e5afa7bac16ade474d87
-- Model: GPT-6

open Bundle Filter Manifold MeasureTheory OMA.S_mo_501686
open scoped BigOperators Bundle ContDiff Manifold RealInnerProductSpace Topology
open Classical

variable (n : ℕ) (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
  [IsContMDiffRiemannianBundle (𝓡 n) (∞ : WithTop ℕ∞) (Euc n) (fun p : M => TangentSpace (𝓡 n) p)]
  [IsRiemannianManifold (𝓡 n) M]
  (r : ℕ) (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)]
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)]
  [FiberBundle (Fib r) V] [VectorBundle ℂ (Fib r) V] [VectorBundle ℝ (Fib r) V]
  [ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Fib r) V (𝓡 n)]
  (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ)

-- The Green identity rules out all smooth eigensections at the adjoint parameter.
theorem OMA.partial_1
    (D : (∀ p : M, V p) → (∀ p : M, V p)) (a : ℂ)
    (G : ∀ (p q : M), p ≠ q → V q →ₗ[ℂ] V p)
    (hh : IsSmoothHermitian n r M V h) (hg : IsGreenFunction n r M V h D a G)
    (s : ∀ p : M, V p) (hs : IsSmoothSec n r M V s)
    (he : ∀ p, D s p = starRingEnd ℂ a • s p) : s = 0 := by
  funext q
  apply hh.2.2.1 q
  have e := hg.2.2.2 q (s q) s hs
  simpa [he] using congrArg Complex.re e.symm

-- Exact size of the principal symbol in the given Hermitian metric.
theorem OMA.partial_2
    (cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p)
    (c : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] (V p →ₗ[ℂ] V p))
    (D : (∀ p : M, V p) → (∀ p : M, V p))
    (hd : IsDiracOperator n r M V h cov c D)
    (p : M) (v : TangentSpace (𝓡 n) p) (u : V p) :
    hnorm h p (c p v u) = Real.sqrt (inner ℝ v v) * hnorm h p u := by
  obtain ⟨_, _, _, _, _, _, _, skew, cliff, _⟩ := hd
  unfold hnorm
  rw [skew, cliff, map_smulₛₗ, ← Real.sqrt_mul (real_inner_self_nonneg (x := v))]
  generalize inner ℝ v v = t
  simp [smul_eq_mul, Complex.mul_re]

-- Remaining analytic steps: prove the local interior mean estimate and
-- linear growth of the L¹ mass around a pole, uniformly in each chart.
-- This reduction absorbs chart-dependent constants and compares the two balls.
theorem OMA.partial_3
    (D : (∀ p : M, V p) → (∀ p : M, V p)) (a : ℂ)
    (G : ∀ (p q : M), p ≠ q → V q →ₗ[ℂ] V p)
    (hg : IsGreenFunction n r M V h D a G)
    (est : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ p ∈ U, ∀ q ∈ U, ∀ (hpq : p ≠ q) (ψ : V q),
        let f := fun y : M => if hy : y ≠ q then hnorm h y (G y q hy ψ) else 0
        let d := dist p q
        hnorm h p (G p q hpq ψ) * d ^ n ≤
          A * ∫ y in Metric.ball p (d / 2), f y ∂(Measure.hausdorffMeasure (n : ℝ)) ∧
        (∫ y in Metric.ball q (2 * d), f y ∂(Measure.hausdorffMeasure (n : ℝ))) ≤
          B * (2 * d) * hnorm h q ψ) :
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ (p q : M) (hpq : p ≠ q) (ψ : V q),
          dist p q < δ →
          hnorm h p (G p q hpq ψ) ≤ C * (dist p q) ^ (1 - (n : ℤ)) * hnorm h q ψ := by
  choose U ho hx A B ha hb he using est
  have hc : Set.univ ⊆ ⋃ x, U x := fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have hc' : Set.univ ⊆ ⋃ i : ↥s, U i.val := by
    intro x hxu
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hxu)
    obtain ⟨his, hui⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i, his⟩, hui⟩
  obtain ⟨δ, hd, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i : ↥s => ho i.val) hc'
  let K := fun i => 2 * A i * B i
  have hk : ∀ i, 0 ≤ K i := fun i => mul_nonneg (mul_nonneg (by norm_num) (ha i).le) (hb i).le
  have hsum := Finset.sum_nonneg (s := s) (fun i _ => hk i)
  refine ⟨1 + ∑ i ∈ s, K i, δ, by linarith, hd, ?_⟩
  intro p q hpq ψ hsmall
  obtain ⟨i, hi⟩ := hδ q (Set.mem_univ _)
  have dp := dist_pos.mpr hpq
  obtain ⟨hm, hl⟩ := he i.val p (hi (Metric.mem_ball.mpr hsmall)) q
    (hi (Metric.mem_ball_self hd)) hpq ψ
  let f := fun y : M => if hy : y ≠ q then hnorm h y (G y q hy ψ) else 0
  have hf : ∀ y, 0 ≤ f y := by
    intro y
    unfold f
    split
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hsub : Metric.ball p (dist p q / 2) ⊆ Metric.ball q (2 * dist p q) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle y p q]
  have hcomp := setIntegral_mono_set (f := f)
    ((hg.2.1 q ψ).integrableOn (s := Metric.ball q (2 * dist p q)))
    (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hsub)
  have hbound := hm.trans (mul_le_mul_of_nonneg_left (hcomp.trans hl) (ha i.val).le)
  have hK : K i.val ≤ 1 + ∑ j ∈ s, K j :=
    (Finset.single_le_sum (fun j _ => hk j) i.property).trans (by linarith)
  have hψ : 0 ≤ hnorm h q ψ := Real.sqrt_nonneg _
  rw [zpow_sub₀ dp.ne', zpow_one, zpow_natCast, ← mul_div_assoc, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos dp n)).mpr
  refine hbound.trans ?_
  calc
    _ = K i.val * dist p q * hnorm h q ψ := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK dp.le) hψ

