import OMAStatements.S_mo_96482
import Mathlib
-- ID: mo-96482
-- UTC: 2026-12-22T17:33:11Z
-- SHA: 8932af9b62b0af58ca003022adef754facedfbbb
-- Model: unknown
-- It remains to exhibit a homeomorphic pair distinguished by the existence
-- of a nonidentity smooth involution. No separate exoticity proof is needed.
open Manifold OMA.S_mo_96482
open scoped ContDiff

theorem OMA.partial_1 (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] :
    HasFaithfulSmoothAction n (Multiplicative (ZMod 2)) M ↔
      ∃ f : M → M, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ f ∧ Function.Involutive f ∧ f ≠ id := by
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have ha : a ≠ 1 := by decide
  have haa : a * a = 1 := by decide
  have cases2 : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = a := by decide
  constructor
  · rintro ⟨ρ, h1, hm, hs, hi⟩
    refine ⟨ρ a, hs a, fun x => ?_, fun h => ha (hi (h.trans (funext h1).symm))⟩
    rw [← hm, haa, h1]
  · rintro ⟨f, hs, hf, hn⟩
    let ρ : Multiplicative (ZMod 2) → M → M := fun g => if g = 1 then id else f
    have e : ρ 1 = id := if_pos rfl
    have b : ρ a = f := if_neg ha
    refine ⟨ρ, fun x => by rw [e]; rfl, ?_, ?_, ?_⟩
    · intro g h x
      rcases cases2 g with rfl | rfl <;> rcases cases2 h with rfl | rfl <;>
        simp only [one_mul, mul_one, haa, e, b, id_eq, hf x]
    · intro g
      rcases cases2 g with rfl | rfl
      · rw [e]; exact contMDiff_id
      · rw [b]; exact hs
    · intro g h he
      rcases cases2 g with rfl | rfl <;> rcases cases2 h with rfl | rfl <;>
        simp_all only [Ne.symm hn]

theorem OMA.partial_2 (n : ℕ) (hn : 4 < n)
    (M N : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ChartedSpace (E n) N] [IsManifold 𝓘(ℝ, E n) ∞ N]
    (homeo : Nonempty (M ≃ₜ N))
    (f : M → M) (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ f)
    (hf : Function.Involutive f) (hne : f ≠ id)
    (rigid : ∀ g : N → N, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ g →
      Function.Involutive g → g = id) :
    ¬ (type_of% @OMA.S_mo_96482.main) := by
  intro transfer
  have exotic : IsEmpty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M N ∞) := by
    refine ⟨fun d => hne ?_⟩
    have eq := rigid (d ∘ f ∘ d.symm) (d.contMDiff.comp (hs.comp d.symm.contMDiff))
      (by intro x; simp [hf (d.symm x)])
    funext x
    apply d.injective
    simpa using congrFun eq (d x)
  obtain ⟨g, hg, hi, hne'⟩ := (OMA.partial_1 n N).mp
    (transfer n hn M N homeo exotic _ ((OMA.partial_1 n M).mpr ⟨f, hs, hf, hne⟩))
  exact hne' (rigid g hg hi)
