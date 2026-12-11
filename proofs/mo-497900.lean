import OMAStatements.S_mo_497900
import Mathlib

-- Problem: mo-497900
-- Upstream: https://mathoverflow.net/questions/497900
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_497900

open OMA.S_mo_497900 Filter
open scoped Asymptotics ContDiff Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem secantAtZero {c q : ℝ → E} {t : ℝ} (hq : WeakPlot q)
    (he : ∀ s, c (t + s) = c t + s • q s) (ℓ : E →L[ℝ] ℝ) :
    HasDerivAt (fun s => ℓ (c s)) (ℓ (q 0)) t := by
  have he' : (fun s => ℓ (c s)) = fun s => ℓ (c t) + (s - t) * ℓ (q (s - t)) := by
    funext s
    have hs := congrArg ℓ (he (s - t))
    simpa [map_add, map_smul, smul_eq_mul, add_sub_cancel] using hs
  rw [he']
  have hs : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hq' := ((hq ℓ).differentiable (by simp) (t - t)).hasDerivAt.comp t
    (h := fun s : ℝ => s - t) hs
  simpa [Function.comp_def] using (hs.mul hq').const_add (ℓ (c t))

private theorem existsCurveDerivative (hE : HasSmoothSecants E)
    {c : ℝ → E} (hc : WeakPlot c) :
    ∃ v, IsCurveDerivative c v ∧ WeakPlot v := by
  choose q hq he using hE c hc
  refine ⟨fun t => q t 0, fun t ℓ => secantAtZero (hq t) (he t) ℓ, ?_⟩
  intro ℓ
  have h : (fun t => ℓ (q t 0)) = deriv (fun s => ℓ (c s)) :=
    funext fun t => (secantAtZero (hq t) (he t) ℓ).deriv.symm
  rw [h]
  exact (contDiff_infty_iff_deriv.mp (hc ℓ)).2

private theorem curveDerivativeUnique [SeparatingDual ℝ E] {c v : ℝ → E}
    (hv : IsCurveDerivative c v) (w : ℝ → E) : IsCurveDerivative c w ↔ w = v := by
  refine ⟨fun hw => ?_, fun h => h ▸ hv⟩
  funext t
  exact SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) |>.mpr fun ℓ => (hw t ℓ).unique (hv t ℓ)

private theorem quadraticSecant (hE : HasSmoothSecants E) {c v b : ℝ → E}
    (hc : WeakPlot c) (hv : IsCurveDerivative c v) (hb : IsCurveDerivative v b)
    [SeparatingDual ℝ E] :
    ∃ r : ℝ → E, WeakPlot r ∧ b 0 = (2 : ℝ) • r 0 ∧
      ∀ t, c t = c 0 + t • v 0 + t ^ 2 • r t := by
  obtain ⟨q, hq, he⟩ := hE c hc 0
  obtain ⟨r, hr, hqeq⟩ := hE q hq 0
  have hv0 : v 0 = q 0 := SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) |>.mpr fun ℓ =>
    (hv 0 ℓ).unique (secantAtZero hq he ℓ)
  refine ⟨r, hr, ?_, ?_⟩
  · apply SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) |>.mpr
    intro ℓ
    let g : ℝ → ℝ := fun t => ℓ (q t)
    have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp (hq ℓ)).2
    have hg : HasDerivAt g (ℓ (r 0)) 0 := secantAtZero hr hqeq ℓ
    have hveq : (fun t => ℓ (v t)) = fun t => g t + t * deriv g t := by
      funext t
      have hceq : (fun s => ℓ (c s)) = fun s => ℓ (c 0) + s * g s := by
        funext s
        simpa [g, smul_eq_mul] using congrArg ℓ (he s)
      have hd := ((hasDerivAt_id t).mul
        ((hq ℓ).differentiable (by simp) t).hasDerivAt).const_add (ℓ (c 0))
      have hv' := hv t ℓ
      rw [hceq] at hv'
      simpa [g, add_comm, id] using hv'.unique hd
    have hd := hg.add ((hasDerivAt_id (0 : ℝ)).mul
      ((hgd.differentiable (by simp) 0).hasDerivAt))
    have hb' := hb 0 ℓ
    rw [hveq] at hb'
    simpa [g, hg.deriv, two_mul, smul_eq_mul] using hb'.unique hd
  · intro t
    have hct : c t = c 0 + t • q t := by simpa using he t
    have hqt : q t = q 0 + t • r t := by simpa using hqeq t
    rw [hct, hqt, hv0, smul_add, smul_smul, pow_two, add_assoc]

private theorem weakLine (p v : E) : WeakPlot (fun t : ℝ => p + t • v) := by
  intro ℓ
  simp only [map_add, map_smul, smul_eq_mul]
  fun_prop

private theorem weakSurface (p v : E) {r : ℝ → E} (hr : WeakPlot r) :
    WeakPlot (fun z : ℝ × ℝ => p + z.1 • v + z.2 • r z.1) := by
  intro ℓ
  have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ => ℓ (r z.1)) :=
    (hr ℓ).comp contDiff_fst
  simp only [map_add, map_smul, smul_eq_mul]
  exact (contDiff_const.add (contDiff_fst.mul contDiff_const)).add (contDiff_snd.mul h)

private theorem affineParameter (a b : ℝ) :
    HasDerivAt (fun t : ℝ => (t * a, t * b)) (a, b) 0 := by
  simpa [id] using ((hasDerivAt_id (0 : ℝ)).mul_const a).prodMk
    ((hasDerivAt_id (0 : ℝ)).mul_const b)

private theorem differentialCombination {U : Set E} {φ : E → ℝ} (hφ : PlotSmooth U φ)
    {p : E} (hp : p ∈ U) (v w : E) (a b : ℝ) :
    differential φ p (a • v + b • w) = a * differential φ p v + b * differential φ p w := by
  let F : ℝ × ℝ → ℝ := fun z => φ (p + z.1 • v + z.2 • w)
  have hc : ContDiffAt ℝ ∞ F (0, 0) :=
    hφ _ (weakSurface p v (r := fun _ => w) (fun ℓ => contDiff_const)) (0, 0)
      (by simpa using hp)
  let L := fderiv ℝ F (0, 0)
  have hd : HasFDerivAt F L (0, 0) := (hc.differentiableAt (by simp)).hasFDerivAt
  have hdir (a b : ℝ) : differential φ p (a • v + b • w) = L (a, b) := by
    have hd' : HasFDerivAt F L ((0 : ℝ) * a, (0 : ℝ) * b) := by simpa using hd
    have hh := hd'.comp_hasDerivAt 0 (affineParameter a b)
    simpa [differential, F, Function.comp_def, smul_add, smul_smul, add_assoc] using hh.deriv
  have h₁ : differential φ p v = L (1, 0) := by simpa using hdir 1 0
  have h₂ : differential φ p w = L (0, 1) := by simpa using hdir 0 1
  rw [hdir, h₁, h₂]
  have hpair : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hpair, map_add, map_smul, map_smul]
  rfl

private theorem lineTaylor {U : Set E} {φ : E → ℝ} (hU : PlotOpen U)
    (hφ : PlotSmooth U φ) {p : E} (hp : p ∈ U) (v : E) :
    (fun t : ℝ => φ (p + t • v) -
      (φ p + t * differential φ p v +
        t ^ 2 / 2 * differential (fun x => differential φ x v) p v))
      =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  let line : ℝ → E := fun t => p + t • v
  let f : ℝ → ℝ := fun t => φ (line t)
  have hc (t : ℝ) (ht : line t ∈ U) : ContDiffAt ℝ ∞ f t :=
    hφ line (weakLine p v) t ht
  have hz : (0 : ℝ) ∈ line ⁻¹' U := by simpa [line] using hp
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp ((hU line (weakLine p v)).mem_nhds hz)
  let s := Metric.ball (0 : ℝ) ε
  have hzero : (0 : ℝ) ∈ s := Metric.mem_ball_self hε
  have hs : IsOpen s := Metric.isOpen_ball
  have hlocal (t : ℝ) (ht : t ∈ s) : ContDiffAt ℝ 2 f t :=
    contDiffAt_infty.mp (hc t (hball ht)) 2
  have H := taylor_isLittleO (n := 2) (convex_ball (0 : ℝ) ε) hzero
    (fun t ht => (hlocal t ht).contDiffWithinAt)
  change (fun t => f t - taylorWithinEval f 2 s 0 t) =o[𝓝[s] 0]
    (fun t : ℝ => (t - 0) ^ 2) at H
  rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hzero)] at H
  have h₁ : iteratedDerivWithin 1 f s 0 = deriv f 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs.uniqueDiffOn _ hzero, iteratedDeriv_one]
    exact (hlocal 0 hzero).of_le (by norm_num)
  have h₂ : iteratedDerivWithin 2 f s 0 = deriv (deriv f) 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs.uniqueDiffOn (hlocal 0 hzero) hzero]
    change iteratedDeriv (1 + 1) f 0 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hshift : (fun t => differential φ (p + t • v) v) = deriv f := by
    funext t
    unfold differential
    have he : (fun u : ℝ => φ (p + t • v + u • v)) = fun u => f (u + t) := by
      funext u
      rw [show f (u + t) = φ (p + (u + t) • v) from rfl, add_smul]
      rw [add_assoc, add_comm (t • v) (u • v)]
    rw [he, deriv_comp_add_const, zero_add]
  have hsecond : differential (fun x => differential φ x v) p v = deriv (deriv f) 0 := by
    unfold differential at ⊢
    change deriv (fun t => differential φ (p + t • v) v) 0 = _
    rw [hshift]
  refine H.congr (fun t => ?_) (fun t => by simp)
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, h₁, h₂, hsecond]
  change f t - (f 0 + _ + _) = f t - (φ p + t * deriv f 0 + _)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.factorial_zero, Nat.factorial_one,
    zero_add, one_mul, mul_one, sub_zero, inv_one, pow_one, smul_eq_mul]
  norm_num [f, line, div_eq_mul_inv, mul_comm]

private theorem surfaceRemainder {U : Set E} {φ : E → ℝ} (hφ : PlotSmooth U φ)
    {p : E} (hp : p ∈ U) (v : E) {r : ℝ → E} (hr : WeakPlot r) :
    (fun t : ℝ => φ (p + t • v + t ^ 2 • r t) - φ (p + t • v) -
      t ^ 2 * differential φ p (r 0)) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  let F : ℝ × ℝ → ℝ := fun z => φ (p + z.1 • v + z.2 • r z.1)
  have hc : ContDiffAt ℝ ∞ F (0, 0) :=
    hφ _ (weakSurface p v hr) (0, 0) (by simpa using hp)
  let L := fderiv ℝ F (0, 0)
  have hd : HasStrictFDerivAt F L (0, 0) := hc.hasStrictFDerivAt (by simp)
  have haxis : differential φ p (r 0) = L (0, 1) := by
    have ha : HasDerivAt (fun u : ℝ => (0, u)) ((0 : ℝ), 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0)
    have hh := hd.hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (0, u)) 0 ha
    simpa [differential, F, Function.comp_def] using hh.deriv
  let path : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t => ((t, t ^ 2), (t, 0))
  have hpath : Continuous path := by dsimp [path]; fun_prop
  have ht : Tendsto path (𝓝 0) (𝓝 ((0, 0), (0, 0))) := by
    simpa [path] using (hpath.continuousAt (x := 0)).tendsto
  have H := (hd.isLittleO.comp_tendsto ht).norm_right
  apply Asymptotics.IsLittleO.of_norm_right
  refine H.congr (fun t => ?_) (fun t => ?_)
  · have hs : ((t, t ^ 2) : ℝ × ℝ) - (t, 0) = t ^ 2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    change F (t, t ^ 2) - F (t, 0) - L ((t, t ^ 2) - (t, 0)) = _
    rw [hs, map_smul, haxis]
    simp [F, smul_eq_mul]
  · simp [path, Prod.norm_def, sq_nonneg]

end OMA.Aux_mo_497900

open OMA.S_mo_497900 OMA.Aux_mo_497900 Filter
open scoped Asymptotics ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_497900.main := by
  intro E _ _ _ _ hE U hU φ hφ Γ c hc hp
  obtain ⟨v, hv, hvs⟩ := existsCurveDerivative hE hc
  obtain ⟨b, hb, _⟩ := existsCurveDerivative hE hvs
  refine ⟨v, b, curveDerivativeUnique hv, curveDerivativeUnique hb, ?_⟩
  obtain ⟨r, hr, hbr, hcurve⟩ := quadraticSecant hE hc hv hb
  have H := (surfaceRemainder hφ hp (v 0) hr).add (lineTaylor hU hφ hp (v 0))
  have hadd :
      differential φ (c 0) (covariantAcceleration Γ (c 0) (v 0) (b 0)) =
        2 * differential φ (c 0) (r 0) + differential φ (c 0) (Γ (c 0) (v 0) (v 0)) := by
    rw [covariantAcceleration, hbr]
    simpa using differentialCombination hφ hp (r 0) (Γ (c 0) (v 0) (v 0)) 2 1
  refine H.congr_left fun t => ?_
  dsimp only [Pi.add_apply, covariantHessian]
  rw [hadd, hcurve t]
  ring
