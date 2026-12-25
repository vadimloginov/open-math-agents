import OMAStatements.S_mo_295919
import Mathlib

-- ID: mo-295919
-- UTC: 2026-12-25T20:18:20Z
-- SHA: b7f874261d4c155a7c011f64097ceeec69518f09
-- Model: unknown
-- Still needed: a zero-framed companion and a smooth sliceness obstruction
-- for all of its braid satellites.
open OMA.S_mo_295919 Set Topology
open scoped ContDiff RealInnerProductSpace

theorem OMA.partial_1 {b : E 2 → E 2 × E 2} (hb : IsBraidPattern b) :
    (fun z => (b z).1) '' circle = circle := by
  let f : E 2 → E 2 := fun z => (b z).1
  have df : Differentiable ℝ f := (hb.1.fst).differentiable (by simp)
  have hn (z : E 2) (hz : z ∈ circle) : ‖z‖ = 1 := by
    simpa [circle,Metric.mem_sphere] using hz
  have fn (z : E 2) (hz : z ∈ circle) : ‖f z‖ = 1 := hn _ (hb.2.2.1 hz).1
  refine Subset.antisymm (fun _ ⟨x,hx,h⟩ => h ▸ (hb.2.2.1 hx).1) ?_
  intro y hy
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0 : E 2) 1).exists_isMaxOn
    ⟨y,hy⟩ (show ContinuousOn (fun z => inner ℝ y (f z)) circle from
      (continuous_const.inner df.continuous).continuousOn)
  let dim : Fact (Module.finrank ℝ (E 2) = 2) := ⟨by simp [E]⟩
  have nx := hn x hx
  have ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [nx]; norm_num)
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1 ne
  let v : E 2 := (B 0).val
  have nv : ‖v‖ = 1 := B.orthonormal.1 0
  have ort : inner ℝ x v = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B 0).property
  let c : ℝ → E 2 := fun t => Real.cos t • x + Real.sin t • v
  have c0 : c 0 = x := by simp [c]
  have cm (t : ℝ) : c t ∈ circle := by
    have H : ‖c t‖ ^ 2 = 1 := by
      simp only [c,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
        ort,norm_smul,nx,nv,Real.norm_eq_abs,sq_abs,mul_one,mul_zero,add_zero]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [circle,Metric.mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg (c t)]
  have dc : HasDerivAt c v 0 := by
    simpa [c] using! (((Real.hasDerivAt_cos 0).smul_const x).add
      ((Real.hasDerivAt_sin 0).smul_const v))
  let w := fderiv ℝ f x v
  have dw : HasDerivAt (f ∘ c) w 0 :=
    (df x).hasFDerivAt.comp_hasDerivAt_of_eq 0 dc c0.symm
  have nw : w ≠ 0 := hb.2.2.2 x hx v ort (norm_ne_zero_iff.mp (by rw [nv]; norm_num))
  have aw : inner ℝ w (f x) = 0 := by
    have H := dw.norm_sq
    have he : (fun t => ‖(f ∘ c) t‖ ^ 2) = fun _ => (1 : ℝ) :=
      funext fun t => by simp [Function.comp,fn _ (cm t)]
    rw [he] at H
    have h := H.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    rw [Function.comp_apply,c0] at h
    rw [real_inner_comm]
    linarith
  have ay : inner ℝ w y = 0 := by
    have H : IsLocalMax (fun t => inner ℝ y ((f ∘ c) t)) 0 := by
      filter_upwards with t
      simp only [Function.comp_apply,c0]
      exact hm (cm t)
    have h := H.hasDerivAt_eq_zero ((hasDerivAt_const (0 : ℝ) y).inner ℝ dw)
    simpa [real_inner_comm y w] using h
  have nfx := fn x hx
  have ny := hn y hy
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero nw
      (norm_ne_zero_iff.mp (by rw [nfx]; norm_num)) ay aw)
  have ab : |a| = 1 := by simpa [← ha,norm_smul,nfx] using ny
  rcases eq_or_eq_neg_of_abs_eq ab with ha'|ha'
  · exact ⟨x,hx,by simpa [ha'] using ha⟩
  · have neg : y = -f x := by simpa [ha'] using ha.symm
    have eq : f ∘ c = fun _ => f x := by
      funext t
      have h : inner ℝ y (f (c t)) ≤ inner ℝ y (f x) := hm (cm t)
      rw [neg,inner_neg_left,inner_neg_left,real_inner_self_eq_norm_sq,nfx] at h
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      change ‖f (c t) - f x‖ = 0
      have H := norm_sub_sq_real (f (c t)) (f x)
      rw [real_inner_comm,fn _ (cm t),nfx] at H
      nlinarith
    rw [eq] at dw
    exact (nw (dw.unique (hasDerivAt_const (0 : ℝ) (f x)))).elim

theorem OMA.partial_2 {T : E 2 × E 2 → E 4} (ht : IsZeroFramedTube T)
    {b : E 2 → E 2 × E 2} (hb : IsBraidPattern b) (y : E 2) (hy : y ∈ circle) :
    ∃ z ∈ Metric.ball (0 : E 2) 1, T (y,z) ∈ (T ∘ b) '' circle ∧
      ∀ p ∈ circle.prod disk, T p = T (y,z) → p = (y,z) := by
  obtain ⟨x,hx,he⟩ := (show y ∈ (fun z => (b z).1) '' circle by
    rw [OMA.partial_1 hb]; exact hy)
  have hz := (hb.2.2.1 hx).2
  refine ⟨(b x).2,hz,⟨x,hx,?_⟩,fun p hp h => ht.1.2.1 hp ⟨hy,Metric.ball_subset_closedBall hz⟩ h⟩
  change (b x).1 = y at he
  rw [← he]
  rfl

theorem OMA.partial_3 {T : E 2 × E 2 → E 4}
    (h : ∀ b : E 2 → E 2 × E 2, IsBraidPattern b → ¬ SmoothlySlice ((T ∘ b) '' circle))
    {p : E 2} (hp : p ∈ Metric.ball (0 : E 2) 1) :
    ¬ SmoothlySlice (T '' circle.prod {p}) := by
  let b : E 2 → E 2 × E 2 := fun x => (x,p)
  have hb : IsBraidPattern b := by
    refine ⟨contDiff_id.prodMk contDiff_const,fun a _ c _ e => congrArg Prod.fst e,
      fun x hx => ⟨hx,hp⟩,?_⟩
    intro x _ v _ hv
    change fderiv ℝ (id : E 2 → E 2) x v ≠ 0
    simpa using hv
  have eq : b '' circle = circle.prod {p} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,rfl⟩
    · rintro ⟨hz,hp'⟩
      exact ⟨z.1,hz,Prod.ext rfl (Eq.symm hp')⟩
  rw [← eq, image_image]
  exact h b hb

