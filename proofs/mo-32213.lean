import OMAStatements.S_mo_32213
import Mathlib

-- Problem: mo-32213
-- Upstream: https://mathoverflow.net/questions/32213
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_32213

namespace OMA.Aux_mo_32213

lemma mul_ae {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, mulL2 g hg M hM hb f x = g x * f x :=
  MemLp.coeFn_toLp _

end OMA.Aux_mo_32213

open OMA.Aux_mo_32213

theorem OMA.solution : type_of% @OMA.S_mo_32213.main := by
  intro X _ μ H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg M hM hb f
    change ‖H.starProjection (mulL2 g hg M hM hb f.val)‖ ≤ M * ‖f.val‖
    refine (H.norm_starProjection_apply_le _).trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
    filter_upwards [mul_ae g hg M hM hb f.val] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  · intro f
    apply Subtype.ext
    unfold toeplitz
    dsimp only
    refine Eq.trans (congrArg H.starProjection ?_) (Submodule.starProjection_eq_self_iff.mpr f.property)
    apply Lp.ext
    filter_upwards [mul_ae (fun _ : X => 1) measurable_const 1 zero_le_one
      (fun _ => by simp) f.val] with x hx
    exact hx.trans (one_mul _)
  · intro g k hg hk M N hM hN hb hc f
    apply Subtype.ext
    simp only [toeplitz, Submodule.coe_add]
    rw [← map_add]
    apply congrArg H.starProjection
    apply Lp.ext
    filter_upwards [mul_ae (fun x => g x + k x) (hg.add hk) (M + N) (add_nonneg hM hN)
      (fun x => (norm_add_le _ _).trans (add_le_add (hb x) (hc x))) f.val,
      mul_ae g hg M hM hb f.val, mul_ae k hk N hN hc f.val,
      Lp.coeFn_add (mulL2 g hg M hM hb f.val) (mulL2 k hk N hN hc f.val)]
      with x hs hu hv ha
    rw [ha, Pi.add_apply, hu, hv, hs, add_mul]
  · intro g hg M hM hb f k
    have hc : ∀ x, ‖starRingEnd ℂ (g x)‖ ≤ M := fun x => by simpa using hb x
    change inner ℂ (H.starProjection (mulL2 g hg M hM hb f.val)) k.val =
      inner ℂ f.val (H.starProjection (mulL2 (fun x => starRingEnd ℂ (g x))
        (Complex.continuous_conj.measurable.comp hg) M hM hc k.val))
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr k.property,
      ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr f.property,
      L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mul_ae g hg M hM hb f.val, mul_ae (fun x => starRingEnd ℂ (g x))
      (Complex.continuous_conj.measurable.comp hg) M hM hc k.val] with x hu hv
    rw [hu, hv]
    exact (inner_smul_left (𝕜 := ℂ) (f.val x) (k.val x) (g x)).trans
      (inner_smul_right (𝕜 := ℂ) (f.val x) (k.val x) (starRingEnd ℂ (g x))).symm
