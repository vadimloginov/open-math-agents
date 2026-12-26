import OMAStatements.S_mo_409415
import Mathlib
-- ID: mo-409415
-- UTC: 2026-12-26T18:59:00Z
-- SHA: 30e497faa241c4f6858fab19fedfcfd12abce9f4
-- Model: GPT-6
-- It remains to construct a countable closed convex cover avoiding C.
open OMA.S_mo_409415 Cardinal Set
universe u
theorem OMA.partial_1 (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (B C : Set X)
    (hb : Cardinal.mk ↥B < Cardinal.lift.{u,0} boundingCardinal)
    (D : ℕ → Set X) (hd : ∀ i, IsClosed (D i) ∧ Convex ℝ (D i) ∧ D i ⊆ Cᶜ)
    (hc : B \ C ⊆ ⋃ i, D i) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧ K n ⊆ Cᶜ) ∧
      B \ C ⊆ ⋃ n, K n := by
  classical
  obtain ⟨f,hf,hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective X
  choose g hg using fun x : B => hs (x : X)
  have small : Cardinal.mk ↥(range g) < boundingCardinal := by
    suffices h : Cardinal.lift.{u} (Cardinal.mk ↥(range g)) < Cardinal.lift.{u} boundingCardinal from Cardinal.lift_lt.mp h
    exact lt_of_le_of_lt (by simpa using Cardinal.mk_range_le_lift (f := g)) hb
  obtain ⟨L,hl,hlc⟩ : ∃ L : ℕ → Set (ℕ → ℕ), (∀ n, IsCompact (L n)) ∧ range g ⊆ ⋃ n, L n := by
    by_contra hn
    exact small.not_ge (csInf_le' (s := {c : Cardinal.{0} | ∃ A : Set (ℕ → ℕ),
      Cardinal.mk ↥A = c ∧ (¬ ∃ K : ℕ → Set (ℕ → ℕ), (∀ n, IsCompact (K n)) ∧ A ⊆ ⋃ n, K n)})
      ⟨range g, rfl, hn⟩)
  let A := fun n => closure (convexHull ℝ (f '' L n))
  have ha (n) : IsCompact (A n) :=
    TotallyBounded.isCompact_of_isClosed ((hl n).image hf).totallyBounded.convexHull.closure isClosed_closure
  let e := Nat.pairEquiv
  refine ⟨fun n => A (e.symm n).1 ∩ D (e.symm n).2, fun n =>
    ⟨(ha _).inter_right (hd _).1, (convex_convexHull ℝ _).closure.inter (hd _).2.1,
      fun x h => (hd _).2.2 h.2⟩, ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hlc (mem_range_self (f := g) ⟨x,hx.1⟩))
  apply mem_iUnion.mpr
  refine ⟨e (j,i), ?_⟩
  rw [Equiv.symm_apply_apply]
  exact ⟨subset_closure (subset_convexHull ℝ _ ⟨_,hj,hg _⟩),hi⟩

#print axioms OMA.partial_1
