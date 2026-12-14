import OMAStatements.S_mo_175747
import Mathlib

-- Problem: mo-175747
-- Upstream: https://mathoverflow.net/questions/175747
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open MeasureTheory OMA.S_mo_175747

namespace OMA.Aux_mo_175747

lemma sep (z : ℂ) (h : ∀ l : ℂ →ₗ[ℝ] ℝ, l z = 0) : z = 0 :=
  Complex.ext (h Complex.reLm) (h Complex.imLm)

lemma holo {d : ℕ} {f : (Fin d → ℂ) → ℂ} {x : Fin d → ℂ}
    (h : DifferentiableAt ℝ f x) (hz : ∀ v, defect f x v = 0) :
    DifferentiableAt ℂ f x := by
  let L := fderiv ℝ f x
  have hi (v) : L (Complex.I • v) = Complex.I • L v := sub_eq_zero.mp (hz v)
  have hc (z : ℂ) (v : Fin d → ℂ) : L (z • v) = z • L v := by
    conv_lhs => rw [← Complex.re_add_im z]
    conv_rhs => rw [← Complex.re_add_im z]
    rw [add_smul, add_smul, mul_smul, mul_smul, Complex.coe_smul,
      Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, map_add,
      map_smul, map_smul, hi]
  let M : (Fin d → ℂ) →L[ℂ] ℂ :=
    { toFun := L
      map_add' := map_add L
      map_smul' := hc
      cont := L.continuous }
  have hm : HasFDerivAt f M x := hasFDerivAt_of_restrictScalars ℝ h.hasFDerivAt rfl
  exact hm.differentiableAt

end OMA.Aux_mo_175747

open OMA.Aux_mo_175747

theorem OMA.solution : type_of% @OMA.S_mo_175747.main := by
  intro d G ho _ μ _
  constructor
  · intro H
    refine ⟨fun f hf => (H f hf).1, ?_⟩
    intro n f hd hint q
    by_contra hn
    obtain ⟨l, hl, hk⟩ := Submodule.exists_le_ker_of_notMem hn
    let a := fun i : Fin n => l (Pi.single i 1)
    have expand (y : Fin n → ℝ) : l y = ∑ i, a i • y i := by
      have hy : y = ∑ i, y i • (Pi.single i 1 : Fin n → ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      simp [a, mul_comm]
    let g := fun x => ∑ i, a i • f i x
    have hg : DifferentiableOn ℂ g G := by
      intro x hx
      have D : HasFDerivAt g (∑ i, a i • fderiv ℝ (f i) x) x :=
        HasFDerivAt.fun_sum (A := fun i x => a i • f i x) fun i _ =>
          ((hd i).differentiableAt (ho.mem_nhds hx)).hasFDerivAt.const_smul (a i)
      apply (holo D.differentiableAt _).differentiableWithinAt
      intro v
      have hz : ∑ i, a i • defect (f i) x v = 0 := by
        apply sep
        intro r
        have h0 : l (fun i => r (defect (f i) x v)) = 0 :=
          hk (Submodule.subset_span (Set.mem_range_self (f :=
            fun p : G × (Fin d → ℂ) × (ℂ →ₗ[ℝ] ℝ) =>
              fun i => p.2.2 (defect (f i) p.1 p.2.1)) (⟨x,hx⟩,v,r)))
        rw [expand] at h0
        simpa only [map_sum, map_smul] using h0
      unfold defect at *
      rw [D.fderiv, sum_apply, sum_apply,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp only [smul_sub, smul_comm (a _) Complex.I, smul_apply] at hz ⊢
      exact hz
    have hp := (H g hg).2
    unfold pairing g at hp
    rw [VectorMeasure.integral_finsetSum (f := fun i (x : G) => a i • f i x)
      _ (fun i _ => (hint i).smul (a i))] at hp
    apply hl
    rw [expand]
    simpa only [pairing, VectorMeasure.integral_fun_smul, map_sum, map_smul, map_zero]
      using congrArg q hp
  · rintro ⟨hi, hs⟩ f hf
    refine ⟨hi f hf, sep _ fun q => ?_⟩
    have hm := hs 1 (fun _ => f) (fun _ => hf.restrictScalars ℝ) (fun _ => hi f hf) q
    have hz (x : G) (v) : defect f x v = 0 := by
      unfold defect
      rw [(hf.differentiableAt (ho.mem_nhds x.property)).fderiv_restrictScalars ℝ]
      simp
    have hb : defectSpan G (fun _ : Fin 1 => f) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      simp [hz]
      rfl
    exact congrFun (show (fun _ : Fin 1 => q (pairing μ f)) = 0 from hb hm) 0
