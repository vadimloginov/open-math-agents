import OMAStatements.S_mo_390272
import Mathlib
-- ID: mo-390272
-- UTC: 2026-12-22T17:15:45Z
-- SHA: eb50ac9caf85a4a1449401e48ddb25a68051a1ae
-- Model: GPT-6
-- Linear interpolation works when the forms have a common positive test
-- vector for each nonzero direction, e.g. when both tame the same J.
-- The general case needs a path avoiding degeneracy without this condition.
open OMA.S_mo_390272
open scoped ContDiff

theorem OMA.partial_1 {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    {A B : LocalForms M 2} (ha : SmoothForm A) (hb : SmoothForm B)
    {K : Set M} (hK : IsCompact K) (he : AgreeOn A B Kᶜ)
    (hp : ∀ a, ∀ u ∈ (chartAt E a).target, ∀ v : E, v ≠ 0 →
      ∃ w : E, 0 < A a u ![v,w] ∧ 0 < B a u ![v,w]) :
    ∃ (F : unitInterval → LocalForms M 2) (L : Set M),
      IsCompact L ∧ AgreeOn (F 0) A Set.univ ∧ AgreeOn (F 1) B Set.univ ∧
      SmoothTopologyPath F ∧ ∀ t, Nondegenerate (F t) ∧ AgreeOn (F t) A Lᶜ := by
  let F : unitInterval → LocalForms M 2 := fun t a =>
    (1 - (t : ℝ)) • A a + (t : ℝ) • B a
  refine ⟨F, K, hK, ?_, ?_, ?_, ?_⟩
  · intro a x _ _
    simp [F]
  · intro a x _ _
    simp [F]
  · intro a k
    have hc (G : LocalForms M 2) (hg : SmoothForm G) :
        ContinuousOn (fun z : unitInterval × E => iteratedFDeriv ℝ k (G a) z.2)
          (Set.univ ×ˢ (chartAt E a).target) := by
      intro z hz
      have hd := (hg.1 a).contDiffAt ((chartAt E a).open_target.mem_nhds hz.2)
      exact ((hd.continuousAt_iteratedFDeriv (k := k) (WithTop.coe_le_coe.mpr le_top)).comp
        (continuous_snd.continuousAt (x := z))).continuousWithinAt
    have ht : Continuous (fun z : unitInterval × E => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    apply ContinuousOn.congr ((((continuous_const (y := (1 : ℝ))).sub ht).continuousOn.smul (hc A ha)).add
      (ht.continuousOn.smul (hc B hb)))
    intro z hz
    have hu := (chartAt E a).open_target.mem_nhds hz.2
    have h₁ := ((ha.1 a).contDiffAt hu).of_le (m := k) (WithTop.coe_le_coe.mpr le_top)
    have h₂ := ((hb.1 a).contDiffAt hu).of_le (m := k) (WithTop.coe_le_coe.mpr le_top)
    dsimp only [F]
    rw [iteratedFDeriv_add_apply (f := (1 - (z.1 : ℝ)) • A a) (g := (z.1 : ℝ) • B a) (h₁.const_smul (1 - (z.1 : ℝ))) (h₂.const_smul (z.1 : ℝ)),
      iteratedFDeriv_const_smul_apply h₁, iteratedFDeriv_const_smul_apply h₂]
    rfl
  · intro t
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro a
      exact ((ha.1 a).const_smul (1 - (t : ℝ))).add ((hb.1 a).const_smul (t : ℝ))
    · intro a b x h₁ h₂
      simp only [F, Pi.add_apply, Pi.smul_apply, ha.2 a b x h₁ h₂, hb.2 a b x h₁ h₂]
      ext m
      simp
    · intro a u hu v hv
      by_contra hn
      obtain ⟨w, h₁, h₂⟩ := hp a u hu v hn
      have hw := hv w
      simp [F] at hw
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht] at hw
        simp at hw
        exact h₁.ne' hw
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) h₁.le)
          (mul_pos ht h₂)).ne' hw
    · intro a x hx hk
      simp only [F, Pi.add_apply, Pi.smul_apply, ← he a x hx hk]
      rw [← add_smul, sub_add_cancel, one_smul]
