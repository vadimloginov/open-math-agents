import OMAStatements.S_mo_487077
import Mathlib

-- ID: mo-487077
-- UTC: 2026-12-23T14:03:05Z
-- Source: 0ebc346572b66f76847990139927d4a4a1c2aafc
-- Upstream main: f527fbf0da0b1786d8a2fc5d1ac50f0d490cd806
-- Model: GPT-6
-- Missing: construction of the group, the Sobolev form estimates,
-- density of H² in H¹, momentum symmetry, and the Coulomb commutator
-- identity with its extension to H¹. Lemma 6 reduces the time integral
-- on H² to the static commutator. Lemma 15 reduces H¹ invariance and
-- the uniform bound to time-independent estimates and density.
open MeasureTheory OMA.S_mo_487077

theorem OMA.partial_1 (U : ℝ → L2R3 ≃ₗᵢ[ℂ] L2R3) (h : GeneratesCoulombGroup U)
    (t : ℝ) (ψ : L2R3) (hp : InH2 ψ) :
    coulombHam (U t ψ) = U t (coulombHam ψ) := by
  obtain ⟨hz, hg, _, hs, hd⟩ := h
  have d := hd ψ hp 0
  have e := hd (U t ψ) (hs t ψ hp) 0
  rw [hz] at d e
  let T := (U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have f := T.hasFDerivAt.comp_hasDerivAt 0 d
  change HasDerivAt (fun s => U t (U s ψ)) (U t ((-Complex.I) • coulombHam ψ)) 0 at f
  have eq : (fun s => U t (U s ψ)) = (fun s => U s (U t ψ)) := by
    funext s
    rw [← hg, ← hg, add_comm]
  rw [eq, map_smul] at f
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) (e.unique f)

theorem OMA.partial_2 (U : ℝ → L2R3 ≃ₗᵢ[ℂ] L2R3) (h : GeneratesCoulombGroup U)
    (t : ℝ) (ψ : L2R3) (hp : InH2 ψ) :
    inner ℂ (U t ψ) (coulombHam (U t ψ)) = inner ℂ ψ (coulombHam ψ) := by
  rw [OMA.partial_1 U h t ψ hp, (U t).inner_map_map]

theorem OMA.partial_3 (j : Fin 3) (φ ψ : L2R3)
    (hφ : MemLp (fun x : R3 => ‖x‖⁻¹ * ‖φ x‖) 2 volume)
    (hψ : MemLp (fun x : R3 => ‖x‖⁻¹ * ‖ψ x‖) 2 volume) :
    Integrable (fun x : R3 => starRingEnd ℂ (φ x) *
      (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * ψ x)) volume := by
  refine (hφ.integrable_mul hψ).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have a := (Lp.memLp φ).aestronglyMeasurable
    have b := (Lp.memLp ψ).aestronglyMeasurable
    have c : Measurable (fun x : R3 => ((x j / ‖x‖ ^ 3 : ℝ) : ℂ)) := by fun_prop
    exact a.star.mul (c.aestronglyMeasurable.mul b)
  simp only [Pi.mul_apply, norm_mul, Complex.norm_conj, Complex.norm_real, norm_div,
    norm_pow, Real.norm_of_nonneg (norm_nonneg x)]
  calc
    _ ≤ ‖φ x‖ * (‖x‖ / ‖x‖ ^ 3 * ‖ψ x‖) := by
      gcongr
      exact PiLp.norm_apply_le x j
    _ = _ := by
      by_cases hx : ‖x‖ = 0
      · simp [hx]
      field_simp

theorem OMA.partial_4 (U : ℝ → L2R3 ≃ₗᵢ[ℂ] L2R3) (h : GeneratesCoulombGroup U)
    (bounds : ∀ u : L2R3, InH2 u →
      momentumNorm u ^ 2 ≤ (inner ℂ u (coulombHam u)).re ∧
      (inner ℂ u (coulombHam u)).re ≤ (momentumNorm u + ‖u‖) ^ 2)
    (t : ℝ) (j : Fin 3) (ψ : L2R3) (hp : InH2 ψ) :
    ‖U (-t) (momentum j (U t ψ)) - momentum j ψ‖ ≤ 2 * momentumNorm ψ + ‖ψ‖ := by
  have comp (u : L2R3) : ‖momentum j u‖ ≤ momentumNorm u := by
    unfold momentumNorm
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun i : Fin 3 => ‖momentum i u‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have b := (bounds (U t ψ) (h.2.2.2.1 t ψ hp)).1
  rw [OMA.partial_2 U h t ψ hp] at b
  have hn : 0 ≤ momentumNorm ψ := Real.sqrt_nonneg _
  have c : momentumNorm (U t ψ) ≤ momentumNorm ψ + ‖ψ‖ :=
    le_of_sq_le_sq (b.trans (bounds ψ hp).2) (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [(U (-t)).norm_map]
  linarith [comp ψ, comp (U t ψ)]

open Filter Topology

theorem OMA.partial_5 (P : L2R3 → L2R3) (f g : ℝ → L2R3) (x : ℝ)
    (a b : L2R3) (hf : HasDerivAt f a x) (hg : HasDerivAt g b x)
    (hc : ContinuousAt (fun s => P (g s)) x)
    (hs : ∀ s, inner ℂ (f x) (P (g s)) = inner ℂ (P (f x)) (g s)) :
    HasDerivAt (fun s => inner ℂ (f s) (P (g s)))
      (inner ℂ a (P (g x)) + inner ℂ (P (f x)) b) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hf hg ⊢
  have l := hf.inner (𝕜 := ℂ) (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have r := (tendsto_const_nhds (x := P (f x))).inner (𝕜 := ℂ) hg
  refine (l.add r).congr' (Eventually.of_forall fun s => ?_)
  simp only [slope_def_module]
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_sub_left,
    inner_sub_right, ← hs, ← hs, ← smul_add]
  congr 1
  abel

set_option maxHeartbeats 800000 in
theorem OMA.partial_6 (U : ℝ → L2R3 ≃ₗᵢ[ℂ] L2R3) (h : GeneratesCoulombGroup U)
    (j : Fin 3)
    (symm : ∀ u v : L2R3, InH2 u → InH2 v →
      inner ℂ u (momentum j v) = inner ℂ (momentum j u) v)
    (cont : ∀ u, InH2 u → Continuous (fun s => momentum j (U s u)))
    (comm : ∀ u v : L2R3, InH2 u → InH2 v →
      inner ℂ ((-Complex.I) • coulombHam u) (momentum j v) +
      inner ℂ (momentum j u) ((-Complex.I) • coulombHam v) =
        ∫ x : R3, starRingEnd ℂ (u x) * (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * v x))
    (t : ℝ) (φ ψ : L2R3) (hf : InH2 φ) (hg : InH2 ψ) :
    inner ℂ φ (U (-t) (momentum j (U t ψ)) - momentum j ψ) =
      ∫ s in (0 : ℝ)..t, ∫ x : R3, starRingEnd ℂ ((U s φ : R3 → ℂ) x) *
        (((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (U s ψ : R3 → ℂ) x) := by
  obtain ⟨hz, law, c, inv, d⟩ := h
  let F := fun s => inner ℂ (U s φ) (momentum j (U s ψ))
  let D := fun s => inner ℂ ((-Complex.I) • U s (coulombHam φ)) (momentum j (U s ψ)) +
    inner ℂ (momentum j (U s φ)) ((-Complex.I) • U s (coulombHam ψ))
  have cd : Continuous D :=
    (((continuous_const (y := -Complex.I)).smul (c (coulombHam φ))).inner (𝕜 := ℂ) (cont ψ hg)).add
      ((cont φ hf).inner (𝕜 := ℂ) ((continuous_const (y := -Complex.I)).smul (c (coulombHam ψ))))
  have hu : GeneratesCoulombGroup U := ⟨hz, law, c, inv, d⟩
  have der (s : ℝ) : HasDerivAt F (D s) s := by
    unfold D
    rw [← OMA.partial_1 U hu s φ hf, ← OMA.partial_1 U hu s ψ hg]
    exact OMA.partial_5 (momentum j) (fun r => U r φ) (fun r => U r ψ) s _ _
      (d φ hf s) (d ψ hg s) (cont ψ hg).continuousAt
      (fun r => symm _ _ (inv s φ hf) (inv r ψ hg))
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := D)
    (fun s _ => der s) (cd.intervalIntegrable 0 t)
  have he (v : L2R3) : inner ℂ φ (U (-t) v) = inner ℂ (U t φ) v := by
    rw [← (U t).inner_map_map φ (U (-t) v), ← law, add_neg_cancel, hz]
    rfl
  rw [inner_sub_right, he]
  unfold F at ft
  rw [hz] at ft
  refine ft.symm.trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  unfold D
  rw [← OMA.partial_1 U hu s φ hf, ← OMA.partial_1 U hu s ψ hg]
  exact comm _ _ (inv s φ hf) (inv s ψ hg)

theorem OMA.partial_7 (U : ℝ → L2R3 ≃ₗᵢ[ℂ] L2R3) (h : GeneratesCoulombGroup U)
    (j : Fin 3)
    (bound : ∀ u v : L2R3, InH2 u → InH2 v →
      ‖momentum j u - momentum j v‖ ^ 2 ≤
        (inner ℂ (u - v) (coulombHam u - coulombHam v)).re)
    (ψ : L2R3) (hp : InH2 ψ) : Continuous (fun s => momentum j (U s ψ)) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have c := h.2.2.1
  have inv := h.2.2.2.1
  have lim := ((tendsto_iff_norm_sub_tendsto_zero.mp ((c ψ).tendsto t)).mul
    (tendsto_iff_norm_sub_tendsto_zero.mp ((c (coulombHam ψ)).tendsto t))).sqrt
  rw [zero_mul, Real.sqrt_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun s => norm_nonneg _) fun s => ?_
  apply Real.le_sqrt_of_sq_le
  have b := bound _ _ (inv s ψ hp) (inv t ψ hp)
  rw [OMA.partial_1 U h s ψ hp, OMA.partial_1 U h t ψ hp] at b
  exact b.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))

theorem OMA.partial_8 (u : L2R3) : 0 ≤ (inner ℂ u (coulombPot u)).re := by
  unfold coulombPot
  split
  next h =>
    rw [MeasureTheory.L2.inner_def]
    change 0 ≤ RCLike.re (K := ℂ) _
    rw [← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u (h.toLp _))]
    apply integral_nonneg_of_ae
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change 0 ≤ (((‖x‖⁻¹ : ℝ) : ℂ) * (‖u x‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  next => simp

theorem OMA.partial_9 (u : L2R3)
    (ibp : ∀ j, inner ℂ u (weakDeriv j (weakDeriv j u)) =
      -inner ℂ (weakDeriv j u) (weakDeriv j u))
    (hardy : ‖coulombPot u‖ ≤ 2 * momentumNorm u) :
    momentumNorm u ^ 2 ≤ (inner ℂ u (coulombHam u)).re ∧
    (inner ℂ u (coulombHam u)).re ≤ (momentumNorm u + ‖u‖) ^ 2 := by
  have kin : (inner ℂ u (-laplacian u)).re = momentumNorm u ^ 2 := by
    unfold momentumNorm laplacian
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), inner_neg_right,
      inner_sum, Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ibp, Complex.neg_re, neg_neg]
    simp only [momentum, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  unfold coulombHam
  rw [inner_add_right, Complex.add_re, kin]
  have upper := (Complex.re_le_norm (inner ℂ u (coulombPot u))).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hardy (norm_nonneg u)))
  exact ⟨le_add_of_nonneg_right (OMA.partial_8 u), by nlinarith [sq_nonneg ‖u‖]⟩

theorem OMA.partial_10 (U : ℝ → L2R3 ≃ₗᵢ[ℂ] L2R3) (h : GeneratesCoulombGroup U)
    (ibp : ∀ u : L2R3, InH2 u → ∀ j, inner ℂ u (weakDeriv j (weakDeriv j u)) =
      -inner ℂ (weakDeriv j u) (weakDeriv j u))
    (hardy : ∀ u : L2R3, InH2 u → ‖coulombPot u‖ ≤ 2 * momentumNorm u)
    (dense : ∀ u : L2R3, InH1 u → ∀ t : ℝ, ∃ f : ℕ → L2R3,
      (∀ n, InH2 (f n)) ∧ Tendsto (fun n => momentumNorm (f n)) atTop (𝓝 (momentumNorm u)) ∧
      Tendsto f atTop (𝓝 u) ∧ (∀ j, Tendsto (fun n => momentum j (f n)) atTop (𝓝 (momentum j u))) ∧
      (∀ j, Tendsto (fun n => momentum j (U t (f n))) atTop (𝓝 (momentum j (U t u)))))
    (t : ℝ) (j : Fin 3) (ψ : L2R3) (hp : InH1 ψ) :
    ‖U (-t) (momentum j (U t ψ)) - momentum j ψ‖ ≤ 2 * momentumNorm ψ + ‖ψ‖ := by
  obtain ⟨f, hf, hn, hl, h₁, h₂⟩ := dense ψ hp t
  have a := ((U (-t)).continuous.tendsto _).comp (h₂ j)
  exact le_of_tendsto_of_tendsto' ((a.sub (h₁ j)).norm) ((hn.const_mul 2).add hl.norm)
    (fun n => OMA.partial_4 U h (fun u hu => OMA.partial_9 u (ibp u hu) (hardy u hu))
      t j (f n) (hf n))

theorem OMA.partial_11 (j : Fin 3) (u v w : L2R3) (hv : IsWeakDeriv j u v)
    (hw : IsWeakDeriv j u w) : v = w := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp v).locallyIntegrable (by norm_num))
    ((Lp.memLp w).locallyIntegrable (by norm_num))
  intro g hg hc
  have hd := Complex.ofRealCLM.contDiff.comp hg
  have hs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left (by simp)
  have he := neg_injective ((hv _ hd hs).symm.trans (hw _ hd hs))
  simpa only [Function.comp_apply, Complex.ofRealCLM_apply, mul_comm, Complex.real_smul] using he

theorem OMA.partial_12 (j : Fin 3) (u v : ℕ → L2R3) (a b : L2R3)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hd : ∀ n, IsWeakDeriv j (u n) (v n)) : IsWeakDeriv j a b := by
  have pair (g : R3 → ℂ) (hg : Continuous g) (hc : HasCompactSupport g) :
      Continuous (fun w : L2R3 => ∫ x : R3, w x * g x) := by
    have hm : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hc
    let z := hm.star.toLp (star g)
    have he : (fun w : L2R3 => ∫ x : R3, w x * g x) = fun w => inner ℂ z w := by
      funext w
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.star.coeFn_toLp] with x hx
      change z x = star (g x) at hx
      rw [RCLike.inner_apply, hx, starRingEnd_apply, star_star]
    rw [he]
    exact continuous_const.inner (𝕜 := ℂ) continuous_id
  intro φ hφ hc
  have h1 := (pair _ ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1))).continuousAt.tendsto.comp hu
  have h2 := ((pair φ hφ.continuous hc).continuousAt.tendsto.comp hv).neg
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall fun n => hd n φ hφ hc)) h2

theorem OMA.partial_13 (f : ℕ → L2R3) (a : L2R3) (hf : ∀ n, InH2 (f n))
    (hl : Tendsto f atTop (𝓝 a)) (hc : ∀ j, CauchySeq (fun n => weakDeriv j (f n))) :
    InH1 a ∧ ∀ j, Tendsto (fun n => momentum j (f n)) atTop (𝓝 (momentum j a)) := by
  have aux (j : Fin 3) : IsWeakDeriv j a (weakDeriv j a) ∧
      Tendsto (fun n => weakDeriv j (f n)) atTop (𝓝 (weakDeriv j a)) := by
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (hc j)
    have hd : IsWeakDeriv j a b := by
      refine OMA.partial_12 j f _ a b hl hb fun n => ?_
      obtain ⟨g, hg, _⟩ := hf n
      have ex : ∃ v, IsWeakDeriv j (f n) v := ⟨g j, hg j⟩
      rw [weakDeriv, dif_pos ex]
      exact ex.choose_spec
    have ex : ∃ v, IsWeakDeriv j a v := ⟨b, hd⟩
    rw [weakDeriv, dif_pos ex, OMA.partial_11 j a _ b ex.choose_spec hd]
    exact ⟨hd, hb⟩
  exact ⟨fun j => ⟨_, (aux j).1⟩, fun j => tendsto_const_nhds.smul (aux j).2⟩

theorem OMA.partial_14 (U : ℝ → L2R3 ≃ₗᵢ[ℂ] L2R3) (h : GeneratesCoulombGroup U)
    (bounds : ∀ u v : L2R3, InH2 u → InH2 v →
      (∀ j, dist (weakDeriv j u) (weakDeriv j v) ^ 2 ≤
        (inner ℂ (u - v) (coulombHam u - coulombHam v)).re) ∧
      (inner ℂ (u - v) (coulombHam u - coulombHam v)).re ≤
        (dist u v + ∑ j, dist (weakDeriv j u) (weakDeriv j v)) ^ 2)
    (f : ℕ → L2R3) (a : L2R3) (hf : ∀ n, InH2 (f n))
    (hl : Tendsto f atTop (𝓝 a)) (hc : ∀ j, CauchySeq (fun n => weakDeriv j (f n)))
    (t : ℝ) :
    InH1 (U t a) ∧ ∀ j, Tendsto (fun n => momentum j (U t (f n))) atTop
      (𝓝 (momentum j (U t a))) := by
  have inv := h.2.2.2.1
  refine OMA.partial_13 (fun n => U t (f n)) _ (fun n => inv _ _ (hf n))
    (((U t).continuous.tendsto a).comp hl) fun j => ?_
  have l := cauchySeq_iff_tendsto_dist_atTop_0.mp hl.cauchySeq
  have m := tendsto_finsetSum Finset.univ
    (fun i _ => cauchySeq_iff_tendsto_dist_atTop_0.mp (hc i))
  have lim := l.add m
  simp only [Finset.sum_const_zero, add_zero] at lim
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) ?_
  rintro ⟨n, k⟩
  have b := (bounds _ _ (inv t _ (hf n)) (inv t _ (hf k))).1 j
  rw [OMA.partial_1 U h t _ (hf n), OMA.partial_1 U h t _ (hf k),
    ← map_sub, ← map_sub, (U t).inner_map_map] at b
  exact le_of_sq_le_sq (b.trans (bounds _ _ (hf n) (hf k)).2)
    (add_nonneg dist_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg))

theorem OMA.partial_15 (U : ℝ → L2R3 ≃ₗᵢ[ℂ] L2R3) (h : GeneratesCoulombGroup U)
    (ibp : ∀ u : L2R3, InH2 u → ∀ j, inner ℂ u (weakDeriv j (weakDeriv j u)) =
      -inner ℂ (weakDeriv j u) (weakDeriv j u))
    (hardy : ∀ u : L2R3, InH2 u → ‖coulombPot u‖ ≤ 2 * momentumNorm u)
    (bounds : ∀ u v : L2R3, InH2 u → InH2 v →
      (∀ j, dist (weakDeriv j u) (weakDeriv j v) ^ 2 ≤
        (inner ℂ (u - v) (coulombHam u - coulombHam v)).re) ∧
      (inner ℂ (u - v) (coulombHam u - coulombHam v)).re ≤
        (dist u v + ∑ j, dist (weakDeriv j u) (weakDeriv j v)) ^ 2)
    (dense : ∀ u : L2R3, InH1 u → ∃ f : ℕ → L2R3, (∀ n, InH2 (f n)) ∧
      Tendsto f atTop (𝓝 u) ∧ ∀ j, CauchySeq (fun n => weakDeriv j (f n))) :
    (∀ t : ℝ, ∀ ψ : L2R3, InH1 ψ → InH1 (U t ψ)) ∧
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ (t : ℝ) (j : Fin 3) (ψ : L2R3), InH1 ψ →
        ‖U (-t) (momentum j (U t ψ)) - momentum j ψ‖ ≤ a * momentumNorm ψ + b * ‖ψ‖) := by
  constructor
  · intro t ψ hp
    obtain ⟨f, hf, hl, hc⟩ := dense ψ hp
    exact (OMA.partial_14 U h bounds f ψ hf hl hc t).1
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  intro t j ψ hp
  rw [one_mul]
  refine OMA.partial_10 U h ibp hardy ?_ t j ψ hp
  intro u hu s
  obtain ⟨f, hf, hl, hc⟩ := dense u hu
  have pm := (OMA.partial_13 f u hf hl hc).2
  refine ⟨f, hf, ?_, hl, pm, (OMA.partial_14 U h bounds f u hf hl hc s).2⟩
  exact (tendsto_finsetSum Finset.univ (fun i _ => (pm i).norm.pow 2)).sqrt

