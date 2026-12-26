import OMAStatements.S_mo_310343
import Mathlib

-- ID: mo-310343
-- UTC: 2026-12-26T15:32:35Z
-- SHA: 8ad93e29e66537994d1f9975ded15e1802e7fa0a
-- Model: GPT-6

open OMA.S_mo_310343
open scoped ContDiff Manifold

-- In global smooth coordinates with height f, exponentiate the height.
set_option maxHeartbeats 1000000 in
theorem OMA.partial_1 {n : ℕ}
    (d : Diffeomorph 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean n)
      (Euclidean n) (Euclidean n) ∞)
    (f : Euclidean n → ℝ) (hf : ContDiff ℝ ∞ f)
    (v : Euclidean n) (hv : ∀ x t, f (x + t • v) = f x + t) :
    IsDiffeomorphicToEuclidean {x | 0 < f (d x)} := by
  let U : TopologicalSpace.Opens (Euclidean n) :=
    ⟨{x | 0 < f (d x)}, isOpen_lt continuous_const (hf.continuous.comp d.continuous)⟩
  let e (x : Euclidean n) := x + (Real.exp (f x) - f x) • v
  let l (x : Euclidean n) := x + (Real.log (f x) - f x) • v
  have he (x) : f (e x) = Real.exp (f x) := by unfold e; rw [hv]; ring
  have hl (x) : f (l x) = Real.log (f x) := by unfold l; rw [hv]; ring
  let g : Euclidean n → U := fun x => ⟨d.symm (e x), by
    change 0 < f (d (d.symm (e x)))
    rw [d.apply_symm_apply, he]
    exact Real.exp_pos _⟩
  let k : U → Euclidean n := fun x => l (d x.val)
  have hkg : Function.LeftInverse k g := by
    intro x
    change l (d (d.symm (e x))) = x
    rw [d.apply_symm_apply]
    unfold l
    rw [he, Real.log_exp]
    unfold e
    rw [add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
  have hgk : Function.RightInverse k g := by
    intro x
    apply Subtype.ext
    change d.symm (e (l (d x.val))) = x.val
    unfold e
    rw [hl, Real.exp_log (show 0 < f (d x.val) from x.property)]
    unfold l
    rw [add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero,
      d.symm_apply_apply]
  refine ⟨U, rfl, ⟨⟨⟨k, g, hgk, hkg⟩, ?_, ?_⟩⟩⟩
  · intro x
    have h : ContDiffAt ℝ ∞ l (d x.val) := by
      have hp : f (d x.val) ≠ 0 := ne_of_gt x.property
      unfold l
      fun_prop
    exact h.contMDiffAt.comp (f := d ∘ (Subtype.val : U → Euclidean n)) x (d.contMDiff.comp contMDiff_subtype_val x)
  · change ContMDiff _ _ ∞ g
    rw [← ContMDiff.subtypeVal_comp_iff]
    have h : ContDiff ℝ ∞ e := by unfold e; fun_prop
    exact d.symm.contMDiff.comp h.contMDiff

theorem OMA.partial_2 {n : ℕ} {f : Euclidean n → ℝ} (hf : Continuous f)
    (h : IsDiffeomorphicToEuclidean {x | 0 < f x})
    {x : Euclidean n} (hx : 0 < f x) :
    connectedComponentIn {y | f y = 0}ᶜ x = {y | 0 < f y} := by
  apply Set.Subset.antisymm
  · intro y hy
    by_contra! hneg
    have hp := @isPreconnected_connectedComponentIn _ _ x {y | f y = 0}ᶜ
    have hx' : x ∈ {y | f y = 0}ᶜ := hx.ne'
    obtain ⟨z,hz,h0⟩ := hp.intermediate_value hy (mem_connectedComponentIn hx')
      hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (f y) (f x) from ⟨le_of_not_gt hneg,hx.le⟩)
    exact connectedComponentIn_subset _ _ hz h0
  · have hp : IsPreconnected {y | 0 < f y} := by
      obtain ⟨U, hu, ⟨d⟩⟩ := h
      rw [← hu, ← Subtype.range_coe (s := (U : Set (Euclidean n)))]
      have := d.symm.surjective.connectedSpace d.symm.continuous
      exact isPreconnected_range continuous_subtype_val
    exact hp.subset_connectedComponentIn hx (fun _ hy => ne_of_gt hy)

-- This covers smooth graphs and their images by ambient diffeomorphisms.
-- What remains is the arbitrary embedding, for which these coordinates
-- are not provided by the hypotheses.
set_option maxHeartbeats 800000 in
theorem OMA.partial_3 {n : ℕ} {M C : Set (Euclidean n)}
    (d : Diffeomorph 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean n)
      (Euclidean n) (Euclidean n) ∞)
    (f : Euclidean n → ℝ) (hf : ContDiff ℝ ∞ f)
    (v : Euclidean n) (hv : ∀ x t, f (x + t • v) = f x + t)
    (hM : M = {x | f (d x) = 0}) (hC : C ∈ ComplementComponents M) :
    IsDiffeomorphicToEuclidean C := by
  obtain ⟨x,hx,rfl⟩ := hC
  subst M
  change f (d x) ≠ 0 at hx
  rcases hx.lt_or_gt with hn | hp
  · have h := OMA.partial_1 d (fun z => -f z) hf.neg (-v) (by
      intro y t
      rw [smul_neg, ← neg_smul, hv]
      ring)
    have he := OMA.partial_2 (f := fun z => -f (d z))
      (hf.continuous.comp d.continuous).neg h (x := x) (neg_pos.mpr hn)
    simp only [neg_eq_zero] at he
    rw [he]
    exact h
  · have h := OMA.partial_1 d f hf v hv
    rw [OMA.partial_2 (f := fun z => f (d z)) (hf.continuous.comp d.continuous) h hp]
    exact h

-- In ambient dimension one no additional coordinate hypothesis is needed.
theorem OMA.partial_4 {M : Set (Euclidean (0+1))} (hM : IsEuclideanHypersurface M)
    {C : Set (Euclidean (0+1))} (hC : C ∈ ComplementComponents M) :
    IsDiffeomorphicToEuclidean C := by
  obtain ⟨g, _, rfl⟩ := hM
  let p : Euclidean 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine OMA.partial_3 (Diffeomorph.refl 𝓘(ℝ, Euclidean 1) (Euclidean 1) ∞)
    (fun z => p z - p (g 0)) (p.contDiff.sub contDiff_const)
    (EuclideanSpace.single 0 1) ?_ ?_ hC
  · intro x t
    have hu : p (EuclideanSpace.single 0 1) = 1 := by
      change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
      simp
    rw [map_add, map_smul, hu, smul_eq_mul]
    ring
  · ext x
    change (∃ y, g y = x) ↔ p x - p (g 0) = 0
    rw [sub_eq_zero]
    constructor
    · rintro ⟨y,rfl⟩
      rw [Subsingleton.elim y 0]
    · intro he
      refine ⟨0, ?_⟩
      ext i
      rw [show i = 0 by omega]
      exact he.symm
