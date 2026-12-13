import OMAStatements.S_mo_462249
import Mathlib

-- Problem: mo-462249
-- Upstream: https://mathoverflow.net/questions/462249
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_462249
open Set Filter Topology

lemma spatial (f g : ℝ → ℝ) (x r : ℝ) (h : ∀ y, f y ≤ f x)
    (df : ∀ y, HasDerivAt f (g y) y) (dg : HasDerivAt g r x) :
    g x = 0 ∧ r ≤ 0 := by
  have hm : IsLocalMax f x := Eventually.of_forall h
  have hz := hm.hasDerivAt_eq_zero (df x)
  refine ⟨hz, ?_⟩
  by_contra! hr
  have he := dg.tendsto_slope.eventually (lt_mem_nhds hr)
  obtain ⟨δ, hd, hs⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨y, hy, hv⟩ := exists_hasDerivAt_eq_slope f g
    (show x < x + δ by linarith) (fun z _ => (df z).continuousAt.continuousWithinAt)
    (fun z _ => df z)
  have hp : 0 < slope g x y := hs ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]), hy.1.ne'⟩
  rw [slope_def_field, hz, sub_zero, hv] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h _)) (by linarith))
    (sub_nonneg.mpr hy.1.le))

lemma temporal (f : ℝ → ℝ) (t r : ℝ) (ht : 0 < t)
    (h : ∀ s ∈ Icc 0 t, f s ≤ f t) (df : HasDerivAt f r t) : 0 ≤ r := by
  apply ge_of_tendsto (df.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioc_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h s ⟨hs.1.le, hs.2⟩)) (sub_nonpos.mpr hs.2)

end OMA.Aux_mo_462249

open OMA.Aux_mo_462249 Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_462249.main := by
  constructor
  · intro F u ux uxx uxxx vt x Fu Fq Fp hf hu hx hxx ht
    have d := hu.prodMk (hx.prodMk hxx)
    have e := ht.unique (hf.comp_hasDerivAt x d)
    change vt x = Fu * ux x + Fq * uxx x + Fp * uxxx x at e
    linarith
  intro P T M K v vt vx vxx a b c hP hT hK hc hp dt dx dxx ha hb eq init z u hu
  suffices bound : ∀ d : ℝ, (∀ y : ℝ, d * y ≤ |y|) →
      d * v z u ≤ K * Real.exp (M * u) by
    apply abs_le.mpr
    constructor
    · have h := bound (-1) (by intro y; simpa using neg_le_abs y)
      linarith
    · simpa using bound 1 (by intro y; simpa using le_abs_self y)
  intro d hd
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
  have lim : Tendsto (fun ε : ℝ => K + ε * u) (𝓝[>] 0) (𝓝 K) := by
    have hlim : ContinuousWithinAt (fun ε : ℝ => K + ε * u) (Ioi 0) 0 := by fun_prop
    simpa using hlim.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let w := fun p : ℝ × ℝ => d * v p.1 p.2 * Real.exp (-M * p.2) - ε * p.2
  have hw : ContinuousOn w (Icc 0 P ×ˢ Icc 0 T) := by
    have hv : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc 0 P ×ˢ Icc 0 T) :=
      hc.mono (fun _ h => ⟨mem_univ _, h.2⟩)
    unfold w
    exact ((continuousOn_const.mul hv).mul (by fun_prop)).sub (by fun_prop)
  obtain ⟨⟨x,t⟩, ⟨_, ht⟩, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0,0), ⟨le_rfl, hP.le⟩, le_rfl, hT⟩ hw
  change t ∈ Icc 0 T at ht
  have maxw (y s : ℝ) (hs : s ∈ Icc 0 T) : w (y,s) ≤ w (x,t) := by
    obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hP y 0
    rw [zero_add] at hn
    have per : Function.Periodic (fun q => v q s) P := fun q => hp q s
    have e : v (y - n • P) s = v y s := per.sub_zsmul_eq n
    have h : w (y - n • P,s) ≤ w (x,t) := hm ⟨⟨hn.1, hn.2.le⟩, hs⟩
    simpa only [w, e] using h
  suffices h : w (x,t) ≤ K by
    have l := (maxw z u hu).trans h
    dsimp [w] at l
    exact sub_le_iff_le_add.mp l
  by_contra! h
  have tp : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro e
    subst t
    exact h.not_ge (by simpa [w] using (hd (v x 0)).trans (init x))
  have ep := Real.exp_pos (-M * t)
  have pos : 0 < d * v x t := by
    apply pos_of_mul_pos_left _ ep.le
    dsimp [w] at h
    linarith [mul_pos hε tp]
  have sp (y : ℝ) : d * v y t ≤ d * v x t := by
    apply le_of_mul_le_mul_right _ ep
    exact (sub_le_sub_iff_right (ε * t)).mp (maxw y t ht)
  obtain ⟨hz, hn⟩ := spatial (fun y => d * v y t) (fun y => d * vx y t) x
    (d * vxx x t) sp (fun y => (dx y t ht).const_mul d) ((dxx x t ht).const_mul d)
  have neg : d * vt x t - M * (d * v x t) ≤ 0 := by
    rw [eq x t ht]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (ha x t ht) hn,
      congrArg (fun r => b x t * r) hz, mul_le_mul_of_nonneg_right (hb x t ht) pos.le]
  have de : HasDerivAt (fun s => Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-M)).exp
  have dl : HasDerivAt (fun s => ε * s) ε t := by
    simpa using (hasDerivAt_id' t).const_mul ε
  have ht' := temporal (fun s => w (x,s)) t _ tp
    (fun s hs => maxw x s ⟨hs.1, hs.2.trans ht.2⟩)
    ((((dt x t ht).const_mul d).mul de).sub dl)
  linarith only [ht', mul_nonpos_of_nonpos_of_nonneg neg ep.le, hε]
