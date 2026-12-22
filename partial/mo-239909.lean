import OMAStatements.S_mo_239909
import Mathlib
-- ID: mo-239909
-- UTC: 2026-12-22T17:13:29Z
-- SHA: adca82f955ede6ee6f7ffe33804b89aa6311924b
-- Model: GPT-6
-- This proves leaf inclusion under local containment of tangent plaques.
-- Existence and local containment for arbitrary center foliations remain open here.
open OMA.S_mo_239909
open scoped Manifold ContDiff Topology

theorem OMA.partial_1 {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Dynamics n M} {D : Distribution n M}
    {R Q : M → M → Prop} (h : Foliates f k D R) (hq : Equivalence Q)
    (hl : ∀ p : E k → M, ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E n) 1 p →
      (∀ v, LinearMap.range (mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) p v).toLinearMap = D (p v)) →
      ∀ v, ∀ᶠ w in 𝓝 v, Q (p v) (p w)) :
    ∀ x y, R x y → Q x y := by
  obtain ⟨B, _, hp, _, hr, _⟩ := h
  intro x y hxy
  replace hxy := (hr x y).mp hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨b, hb, v, w, z, rfl, rfl⟩ := h
    let p : E k → M := fun t => b (t,z)
    have ht := (hp b hb).2 z
    have hc : IsLocallyConstant (fun t => Q (p v) (p t)) := by
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro t
      filter_upwards [hl p ht.1 ht.2 t] with u hu
      exact propext ⟨fun a => hq.trans a (hq.symm hu), fun a => hq.trans a hu⟩
    exact Eq.mp (hc.apply_eq_of_preconnectedSpace v w) (hq.refl (p v))
  | refl x => exact hq.refl x
  | symm _ _ _ ih => exact hq.symm ih
  | trans _ _ _ _ _ ih ij => exact hq.trans ih ij
