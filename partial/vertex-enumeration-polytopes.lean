import OMAStatements.S_vertex_enumeration_polytopes
import Mathlib
-- ID: vertex-enumeration-polytopes
-- UTC: 2026-12-24T10:52:32Z
-- Source: acea9b2f0d3bbbf05f93bf1d5d8d96056574c923
-- Upstream: f4d907d49085c8eeb14ca54a3d8238395c78d443
-- Model: GPT-6
-- Missing: a uniform TM2 computing the list in output-polynomial time.

open OMA.S_vertex_enumeration_polytopes Filter Topology

set_option maxHeartbeats 1200000 in
theorem OMA.partial_1 {m d : ℕ} (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) :
    ∃ V : List (Fin d → ℚ), V.Nodup ∧ (∀ v, v ∈ V ↔ IsVertex A b v) ∧
      V.length ≤ 2 ^ m := by
  classical
  let L (i : Fin m) (x : Fin d → ℚ) := ∑ j, A i j * x j
  let S := {v | IsVertex A b v}
  let active (x : S) : Set (Fin m) := {i | L i x.val = b i}
  have inj : Function.Injective active := by
    intro x y he
    let z (t : ℚ) (j : Fin d) := x.val j + t * (y.val j - x.val j)
    have hz : ∀ᶠ t in 𝓝 (0 : ℚ), z t ∈ polyhedron A b := by
      change ∀ᶠ t in 𝓝 (0 : ℚ), ∀ i, L i (z t) ≤ b i
      apply eventually_all.mpr
      intro i
      by_cases h : L i x.val = b i
      · have hy : L i y.val = b i := show i ∈ active y from he ▸ (show i ∈ active x from h)
        apply Eventually.of_forall
        intro t
        have eq : L i (z t) = L i x.val + t * (L i y.val - L i x.val) := by
          simp only [L, z, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum]
          congr 1
          congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
        simp [eq, h, hy]
      · have hc : Continuous (fun t => L i (z t)) := by unfold L z; fun_prop
        have hlt : L i (z 0) < b i := by
          have h0 : z 0 = x.val := by ext j; simp [z]
          rw [h0]
          exact lt_of_le_of_ne (x.property.1 i) h
        exact ((hc.continuousAt (x := 0)).eventually (gt_mem_nhds hlt)).mono (fun _ hlt => hlt.le)
    have hn : ∀ᶠ t in 𝓝 (0 : ℚ), z (-t) ∈ polyhedron A b :=
      (continuous_neg.tendsto' 0 0 neg_zero).eventually hz
    obtain ⟨t, ⟨ht, ht'⟩, hpos⟩ :=
      ((hz.and hn).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and
        self_mem_nhdsWithin).exists
    have e := x.property.2 _ _ ht ht' (by intro j; unfold z; ring)
    apply Subtype.ext
    funext j
    have e' := congrFun e j
    unfold z at e'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp
      (show t * (x.val j - y.val j) = 0 by linarith)).resolve_left
        (ne_of_gt (show 0 < t from hpos))))
  let : Finite S := Finite.of_injective active inj
  let := Fintype.ofFinite S
  refine ⟨S.toFinset.toList, Finset.nodup_toList _, ?_, ?_⟩
  · simp [S]
  · simpa using Fintype.card_le_of_injective active inj

#print axioms OMA.partial_1
