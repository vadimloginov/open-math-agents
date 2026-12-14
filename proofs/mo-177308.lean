import OMAStatements.S_mo_177308
import Mathlib

-- Problem: mo-177308
-- Upstream: https://mathoverflow.net/questions/177308
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set
open scoped Manifold ContDiff


namespace OMA.Aux_mo_177308
open OMA.S_mo_177308 Filter Metric
open scoped Topology
noncomputable section

abbrev E := Model 4
abbrev B := ↥(closedBall (0 : E) 2)

def J : ModelWithCorners ℝ E B where
  toFun := Subtype.val
  invFun x := ⟨(2 / max 2 ‖x‖ : ℝ) • x, by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)⟩
  source := univ
  target := closedBall 0 2
  map_source' x _ := x.property
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    have h := x.property
    rw [mem_closedBall, dist_zero_right] at h
    apply Subtype.ext
    simp [max_eq_left h]
  right_inv' x hx := by
    rw [mem_closedBall, dist_zero_right] at hx
    simp [max_eq_left hx]
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [Subtype.range_coe]
    exact convex_closedBall _ _
  nonempty_interior' := by
    rw [Subtype.range_coe, interior_closedBall]
    exact ⟨0, mem_ball_self (by norm_num)⟩
    norm_num
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop (disch := intros; positivity)

lemma deriv {V H Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (I : ModelWithCorners ℝ V H) {f : H → Z} (hf : ContMDiff I 𝓘(ℝ,Z) ∞ f)
    (x : H) (hx : range I ∈ 𝓝 (I x)) :
    mfderiv I 𝓘(ℝ,Z) f x = fderiv ℝ (f ∘ I.symm) (I x) := by
  unfold mfderiv
  refine Eq.trans (if_pos ((hf x).mdifferentiableAt (by simp))) ?_
  change fderivWithin ℝ (f ∘ I.symm) (range I) (I x) = _
  exact fderivWithin_of_mem_nhds hx

abbrev L : E →L[ℝ] Target 4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearMap
abbrev P : E →L[ℝ] ℝ := EuclideanSpace.proj 0
def e : Target 4 := Pi.single 0 1

def G (p : E × ℝ) := L p.1 + (P p.1 ^ 2 - 2 * P p.1 + 1 - p.2) • e

lemma smooth : ContDiff ℝ ∞ G := by unfold G; fun_prop

lemma total (p : E × ℝ) : Function.Surjective (fderiv ℝ G p) := by
  have a := P.hasFDerivAt.comp p hasFDerivAt_fst
  have d := (L.hasFDerivAt.comp p hasFDerivAt_fst).add
    (((((a.pow 2).sub (a.const_mul 2)).add_const 1).sub hasFDerivAt_snd).smul_const e)
  unfold G
  erw [d.fderiv]
  intro y
  refine ⟨(WithLp.toLp 2 y, 2 * P p.1 * y 0 - 2 * y 0), ?_⟩
  change y + ((2 • P p.1 ^ (2 - 1 : ℕ)) * y 0 - 2 * y 0 -
    (2 * P p.1 * y 0 - 2 * y 0)) • e = y
  simp [two_mul]

lemma top (x : E) (h : 2 * P x - 1 ≠ 0) :
    Function.Surjective (fderiv ℝ (fun z => G (z, 1)) x) := by
  have a := P.hasFDerivAt (x := x)
  have d := (L.hasFDerivAt (x := x)).add
    (((((a.pow 2).sub (a.const_mul 2)).add_const 1).sub_const 1).smul_const e)
  unfold G
  erw [d.fderiv]
  intro y
  let v : Target 4 := Function.update y 0 (y 0 / (2 * P x - 1))
  refine ⟨WithLp.toLp 2 v, ?_⟩
  change v + ((2 • P x ^ (2 - 1 : ℕ)) * v 0 - 2 * v 0) • e = y
  ext i
  by_cases hi : i = 0
  · subst i
    simp [v, e]
    change 2 * x 0 - 1 ≠ 0 at h
    field_simp
    ring
  · simp [v, e, hi]

lemma restricted {V H Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (I : ModelWithCorners ℝ V H) {g : V → Z} (hg : ContDiff ℝ ∞ g)
    (x : H) (hx : range I ∈ 𝓝 (I x)) (hs : Function.Surjective (fderiv ℝ g (I x))) :
    Function.Surjective (mfderiv I 𝓘(ℝ,Z) (g ∘ I) x) := by
  have he : (g ∘ I) ∘ I.symm =ᶠ[𝓝 (I x)] g := by
    filter_upwards [hx] with z hz using congrArg g (I.right_inv hz)
  have hd := deriv I ((contMDiff_iff_contDiff.mpr hg).comp I.contMDiff) x hx
  exact hd.trans (he.fderiv_eq (𝕜 := ℝ)) ▸ hs

lemma isolated (f : E → Target 3) (hd : ContDiffAt ℝ ∞ f 0)
    (hs : Function.Surjective (fderiv ℝ f 0))
    (hi : ∀ᶠ z in 𝓝 (0 : E), f z = f 0 → z = 0) : False := by
  let A := fderiv ℝ f 0
  have ha : A.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hd' := hd.hasStrictFDerivAt (by simp)
  let K := A.toLinearMap.ker
  let u := hd'.implicitFunction f A ha (f 0)
  have ht : Tendsto u (𝓝 (0 : K)) (𝓝 0) :=
    hd'.tendsto_implicitFunction ha tendsto_const_nhds tendsto_id
  have hp : Tendsto (fun z : K => (f 0, z)) (𝓝 0) (𝓝 (f 0, (0 : K))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : u =ᶠ[𝓝 (0 : K)] fun _ => 0 := by
    filter_upwards [ht.eventually hi, hp.eventually (hd'.map_implicitFunction_eq ha)]
      with z hz hz' using hz hz'
  have hu : K.subtypeL = 0 := (hd'.to_implicitFunction ha).hasFDerivAt.unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : E) (0 : K)).congr_of_eventuallyEq he)
  have hk : A.toLinearMap.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact DFunLike.congr_fun hu (⟨x, hx⟩ : K)
  have hr := A.toLinearMap.finrank_range_add_finrank_ker
  rw [ha, hk] at hr
  simp [E, Model, Target] at hr

lemma shape {x : E} {t : ℝ} (h : G (x,t) = 0) :
    x = PiLp.single 2 0 (P x) ∧ P x ^ 2 - P x + 1 = t := by
  constructor
  · ext i
    by_cases hi : i = 0
    · subst i
      simp [P]
    · have hh := congrFun h i
      change x i + _ * e i = 0 at hh
      simpa [e, hi] using hh
  · have hh := congrFun h 0
    change P x + (P x ^ 2 - 2 * P x + 1 - t) * e 0 = 0 at hh
    simp [e] at hh ⊢
    linarith

def W : Set (B × ℝ) := {p | p.2 ∈ Icc 0 1 ∧ G (J p.1,p.2) = 0}

lemma rangeJ : range J = closedBall 0 2 := Subtype.range_coe

lemma inside {p : B × ℝ} (hp : p ∈ W) : range J ∈ 𝓝 (J p.1) := by
  rw [_root_.mem_nhds_iff, rangeJ]
  refine ⟨ball 0 2, ball_subset_closedBall, isOpen_ball, ?_⟩
  obtain ⟨a,b⟩ := shape hp.2
  rw [mem_ball, dist_zero_right, a, PiLp.norm_single, Real.norm_eq_abs]
  have ht := hp.1.2
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (P (J p.1) - 1)]

lemma bottom (x : B) (h : x ∈ slice W 0) : False := by
  have hh := (shape h.2).2
  nlinarith [sq_nonneg (P (J x) - 1/2)]

lemma framed : FramedCobordism J 1 W := by
  have hc : Continuous (fun p : B × ℝ => G (J p.1,p.2)) :=
    smooth.continuous.comp ((J.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨?_, ?_, univ, fun p => G (J p.1,p.2), isOpen_univ, ?_, ?_, ?_, ?_⟩
  · have hb : IsCompact (univ : Set B) := isCompact_univ
    exact (hb.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_snd).inter (isClosed_eq hc continuous_const))
      (fun p hp => ⟨mem_univ _, hp.1⟩)
  · intro p hp
    exact ⟨mem_interior_iff_mem_nhds.mpr (inside hp), hp.1⟩
  · exact ((contMDiff_iff_contDiff.mpr smooth).comp
      ((J.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)).contMDiffOn
  · ext p
    simp [W]
  · intro p hp
    have hh : range (J.prod 𝓘(ℝ)) ∈ 𝓝 ((J.prod 𝓘(ℝ)) p) := by
      apply Filter.mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds (inside hp))
      rintro ⟨z,t⟩ ⟨x, hx⟩
      exact ⟨(x,t), Prod.ext hx rfl⟩
    have hc' : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ, Target 4) ∞ (fun q : B × ℝ => G (J q.1,q.2)) :=
      (contMDiff_iff_contDiff.mpr smooth).comp
        ((J.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)
    have he : (fun q : E × ℝ => G (J (J.symm q.1),q.2)) =ᶠ[𝓝 (J p.1,p.2)] G := by
      filter_upwards [hh] with q hq using congrArg G ((J.prod 𝓘(ℝ)).right_inv hq)
    unfold mfderiv
    have hd := (hc' p).mdifferentiableAt (by simp)
    erw [if_pos hd]
    change Function.Surjective (fderivWithin ℝ (fun q : E × ℝ => G (J (J.symm q.1),q.2))
      (range (J.prod 𝓘(ℝ))) (J p.1,p.2))
    change range (J.prod 𝓘(ℝ)) ∈ 𝓝 (J p.1,p.2) at hh
    rw [fderivWithin_of_mem_nhds hh, he.fderiv_eq]
    exact total _
  · intro t x hx ht
    rcases ht with rfl | rfl
    · exact (bottom x hx).elim
    have hn : 2 * P (J x) - 1 ≠ 0 := by
      intro he
      have hh := (shape hx.2).2
      have ha : P (J x) = 1/2 := by linarith
      rw [ha] at hh
      norm_num at hh
    exact restricted J (g := fun z => G (z,1))
      (smooth.comp (contDiff_id.prodMk contDiff_const)) x (inside hx) (top _ hn)

lemma impossible (h : IsRegularZeroSet J 3 (slice W 1)) : False := by
  obtain ⟨f,hf,ha,hs⟩ := h
  have hn : range J ∈ 𝓝 (0 : E) := by
    rw [rangeJ]
    exact closedBall_mem_nhds _ (by norm_num)
  have hz := J.right_inv (mem_of_mem_nhds hn)
  have hx : J.symm 0 ∈ slice W 1 := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    change G (J (J.symm 0), 1) = 0
    rw [hz]
    simp [G]
  have hs' := hs _ hx
  have hd := deriv J hf (J.symm 0) (by rwa [hz])
  have hs'' : Function.Surjective (fderiv ℝ (f ∘ J.symm) (J (J.symm 0))) := by
    rw [← hd]
    exact hs'
  rw [hz] at hs''
  apply isolated _ ((hf _).comp 0 (J.contMDiffOn_symm.contMDiffAt hn)).contDiffAt hs''
  rw [ha] at hx
  filter_upwards [hn, (P.continuous.continuousAt.eventually (gt_mem_nhds
    (show P 0 < 1 by simp)))] with z hz' hlt
  intro he
  have hy : J.symm z ∈ slice W 1 := by
    rw [ha]
    exact he.trans (show f (J.symm 0) = 0 from hx)
  obtain ⟨a,b⟩ := shape hy.2
  rw [J.right_inv hz'] at a b
  have hh : P z * (P z - 1) = 0 := by linarith
  have hp : P z = 0 := (mul_eq_zero.mp hh).resolve_right (ne_of_lt (sub_neg.mpr hlt))
  rw [hp] at a
  rw [a]
  ext i
  simp [PiLp.single_apply]

lemma emptyRegular : IsRegularZeroSet J 3 (slice W 0) := by
  refine ⟨fun _ => 1, contMDiff_const, ?_, fun x hx => (bottom x hx).elim⟩
  ext x
  exact ⟨fun hx => (bottom x hx).elim, fun hx => (one_ne_zero (show (1 : Target 3) = 0 from hx)).elim⟩

end
end OMA.Aux_mo_177308

open OMA.Aux_mo_177308 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177308.main) := by
  intro h
  exact impossible (h 4 1 B B J (by norm_num) W framed emptyRegular)
