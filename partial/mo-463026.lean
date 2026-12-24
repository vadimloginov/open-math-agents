import OMAStatements.S_mo_463026
import Mathlib

-- Problem: mo-463026
-- UTC: 2026-12-24T11:23:02Z
-- Upstream: ce07dc850698919d4ff8aefb6f9d87cdaa87cc0c
-- Model: GPT-6
-- A sign-reversing involution suffices even before quotienting by the radical.
-- Still needed: a closed connected spin topological four-manifold with
-- such pairing data and a proof that it admits no smooth atlas.

open OMA.S_mo_463026

theorem OMA.partial_1 {X : Type} [TopologicalSpace X]
    (B : Cochain X ℝ 2 →+ Cochain X ℝ 2 →+ ℝ)
    (T : Cochain X ℝ 2 → Cochain X ℝ 2)
    (pres : ∀ u, Cocycle u → Cocycle (T u))
    (inv : Function.Involutive T)
    (symmB : ∀ u v, Cocycle u → Cocycle v → B u v = B v u)
    (rev : ∀ u v, Cocycle u → Cocycle v → B (T u) (T v) = -B u v)
    (detect : ∀ u v, Cocycle u → Cocycle v → (CupVanishes u v ↔ B u v = 0)) :
    SignatureZero X := by
  have skew : ∀ u v, Cocycle u → Cocycle v → B (T u) v = -B u (T v) := by
    intro u v hu hv
    simpa only [inv v] using rev u (T v) hu (pres v hv)
  let L : Set (Cochain X ℝ 2) :=
    {u | Cocycle u ∧ ∀ v, Cocycle v → B u v = B (T u) v}
  refine ⟨L, fun u => ⟨?_, ?_⟩⟩
  · intro hu
    refine ⟨hu.1, fun v hv => (detect u v hu.1 hv.1).2 ?_⟩
    have e := hu.2 v hv.1
    rw [skew u v hu.1 hv.1, symmB u (T v) hu.1 (pres v hv.1),
      ← hv.2 u hu.1, symmB v u hv.1 hu.1] at e
    linarith
  · rintro ⟨hu, orth⟩
    refine ⟨hu, fun v hv => ?_⟩
    have hc : Cocycle (v + T v) := by
      intro s hs
      simp only [delta, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      change delta v s + delta (T v) s = 0
      rw [hv s hs, pres v hv s hs, add_zero]
    have hm : v + T v ∈ L := by
      refine ⟨hc, fun w hw => ?_⟩
      rw [skew _ _ hc hw, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
        skew v w hv hw, rev v w hv hw]
      ring
    have e := (detect u _ hu hc).1 (orth _ hm)
    rw [map_add] at e
    rw [skew u v hu hv]
    exact eq_neg_of_add_eq_zero_left e
