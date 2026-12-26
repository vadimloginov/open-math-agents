import OMAStatements.S_mo_212906
import Mathlib
-- ID: mo-212906
-- UTC: 2026-12-26T13:20:38Z
-- Source: 14857f0bfe4d5d7c040603a792dc054519c120e3
-- Model: GPT-6
-- A monomorphism over Q from y² = f(x) forces infinitely many K-points.
-- The missing step is to treat varieties without such a curve.

open AlgebraicGeometry CategoryTheory Polynomial OMA.S_mo_212906

theorem OMA.partial_1 (f : ℚ[X]) (V : Scheme.{0}) (v : V ⟶ Spec (CommRingCat.of ℚ))
    (j : Spec (CommRingCat.of (AdjoinRoot (X ^ 2 - C f))) ⟶ V) [Mono j]
    (hj : j ≫ v = Spec.map (CommRingCat.ofHom
      ((AdjoinRoot.of (X ^ 2 - C f)).comp (C : ℚ →+* ℚ[X])))) :
    Infinite (compositumPoints V v) := by
  let K := ↥quadraticCompositum
  let g : ℚ[X][X] := X ^ 2 - C f
  let i (t : ℚ) := (algebraMap ℚ K).comp (evalRingHom t)
  have ex (t : ℚ) : ∃ a : K, g.eval₂ (i t) a = 0 := by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap ℚ (AlgebraicClosure ℚ) (f.eval t)) (show 0 < 2 by decide)
    have hmem : b ∈ quadraticCompositum :=
      IntermediateField.subset_adjoin ℚ _ (show ∃ d : ℚ,
        b ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) d from ⟨_, hb⟩)
    refine ⟨⟨b, hmem⟩, ?_⟩
    rw [show g = X ^ 2 - C f from rfl, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    exact Subtype.ext hb
  choose a ha using ex
  let u (t : ℚ) := AdjoinRoot.lift (i t) (a t) (ha t)
  have hu (t : ℚ) (p : ℚ[X]) : u t (AdjoinRoot.of g p) = i t p :=
    AdjoinRoot.lift_of (ha t)
  have hbase (t : ℚ) : Spec.map (CommRingCat.ofHom (u t)) ≫ j ≫ v = compositumToBase := by
    rw [hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    unfold compositumToBase
    congr 2
    apply RingHom.ext
    intro q
    change u t (AdjoinRoot.of g (C q)) = algebraMap ℚ K q
    rw [hu]
    simp [i]
  let pts (t : ℚ) : compositumPoints V v :=
    ⟨Spec.map (CommRingCat.ofHom (u t)) ≫ j, by rw [Category.assoc]; exact hbase t⟩
  apply Infinite.of_injective pts
  intro s t h
  have he := Spec.map_injective ((cancel_mono j).mp (congrArg Subtype.val h))
  have hv := congrArg (fun r => CommRingCat.Hom.hom r (AdjoinRoot.of g X)) he
  change u s (AdjoinRoot.of g X) = u t (AdjoinRoot.of g X) at hv
  rw [hu, hu] at hv
  apply (algebraMap ℚ K).injective
  simpa [i] using hv
