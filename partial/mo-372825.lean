import OMAStatements.S_mo_372825
import Mathlib

-- ID: mo-372825
-- UTC: 2026-12-25T23:10:26Z
-- SHA: 8e7cfb2dd4bd39ef7a2878ce0ca2fdac27201eba
-- Model: GPT-6

open OMA.S_mo_372825 Filter Topology Set

-- Every parametrized punctured sphere fibre has a perfect nonempty closure
-- of points of failure of complex differentiability. The product hypothesis
-- gives no bound on this exceptional set, so existence remains undecided.
theorem OMA.partial_1 {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {A : Atlas n X} (hb : BrodyHyperbolic A) (e : X ≃ₜ P × SphereTwo)
    (p : P) (q : SphereTwo) (j : ℂ ≃ₜ ↥({q}ᶜ : Set SphereTwo)) :
    let f := fun z : ℂ => e.symm (p, (j z).val)
    let bad := {z : ℂ | ∃ i, f z ∈ (A i).source ∧
      ¬ DifferentiableAt ℂ (fun u => A i (f u)) z}
    ∃ g : (ℕ → Bool) → ℂ, range g ⊆ closure bad ∧ Continuous g ∧ Function.Injective g := by
  intro f bad
  have hc : Continuous f :=
    e.symm.continuous.comp (continuous_const.prodMk (continuous_subtype_val.comp j.continuous))
  have hn : bad.Nonempty := by
    by_contra he
    have h := hb f hc (fun i z hz => by
      by_contra hd
      exact he ⟨z, i, hz, hd⟩) 1
    exact one_ne_zero (j.injective (Subtype.ext (congrArg Prod.snd (e.symm.injective h))))
  have hp : Preperfect bad := by
    intro z hz
    rcases hz with ⟨i, hi, hd⟩
    rw [accPt_iff_frequently_nhdsNE]
    by_contra h
    apply hd
    apply AnalyticAt.differentiableAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · have hU : ∀ᶠ u in 𝓝 z, f u ∈ (A i).source :=
        hc.continuousAt ((A i).open_source.mem_nhds hi)
      filter_upwards [not_frequently.mp h, hU.filter_mono nhdsWithin_le_nhds] with u hu hui
      by_contra hdu
      exact hu ⟨i, hui, hdu⟩
    · exact ((A i).continuousAt hi).comp hc.continuousAt
  exact hp.perfect_closure.exists_nat_bool_injection (hn.mono subset_closure)
