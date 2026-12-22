import OMAStatements.S_mo_435612
import Mathlib

-- ID: mo-435612
-- UTC: 2026-12-22T18:36:30Z
-- SHA: c65e4aa395e3ff6a75a159978d9344a0343a826c
-- Model: GPT-6

open OMA.S_mo_435612

-- A common cutoff follows from finite generation of the total kernel.
-- Still needed: show a nonzero class killed on π₂ forces homology kernels
-- in unbounded degrees, or contradicts finite generation in a fixed degree.
theorem OMA.partial_1 {A B : ℕ → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (B i)] (g : ∀ i, A i →+ B i)
    (h : (DirectSum.map g).ker.FG) :
    ∃ N : ℕ, ∀ k > N, Function.Injective (g k) := by
  classical
  obtain ⟨s, hs⟩ := h
  let t := s.biUnion (fun x => x.support)
  refine ⟨t.sup id, ?_⟩
  intro k hk
  have vanish : (DirectSum.map g).ker ≤
      (DFinsupp.evalAddMonoidHom (β := A) k).ker := by
    rw [← hs, AddSubgroup.closure_le]
    intro x hx
    change x k = 0
    apply DFinsupp.notMem_support_iff.mp
    intro hm
    exact (not_le_of_gt hk) (Finset.le_sup (f := id)
      (show k ∈ t from Finset.mem_biUnion.mpr ⟨x, hx, hm⟩))
  intro x y he
  have hm : DirectSum.of A k (x - y) ∈ (DirectSum.map g).ker := by
    rw [AddMonoidHom.mem_ker, DirectSum.map_of, map_sub, he, sub_self, map_zero]
  have hz := vanish hm
  change (DirectSum.of A k (x - y)) k = 0 at hz
  rwa [DirectSum.of_eq_same, sub_eq_zero] at hz

theorem OMA.partial_2 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (h : FiniteTotalKernel f) :
    ∃ N : ℕ, ∀ k > N, Function.Injective
      ((IntegralHomology k).map (TopCat.ofHom f)).hom :=
  OMA.partial_1 (fun k => ((IntegralHomology k).map (TopCat.ofHom f)).hom) h

theorem OMA.partial_3 {A B : ℕ → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (B i)] (g : ∀ i, A i →+ B i)
    (h : (DirectSum.map g).ker.FG) (k : ℕ) : (g k).ker.FG := by
  let ev := DFinsupp.evalAddMonoidHom (β := A) k
  have he : (DirectSum.map g).ker.map ev = (g k).ker := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change DirectSum.map g z = 0 at hz
      change g k (z k) = 0
      rw [← DirectSum.map_apply g, hz]
      rfl
    · intro hx
      refine ⟨DirectSum.of A k x, ?_, DirectSum.of_eq_same (β := A) k x⟩
      rw [AddMonoidHom.mem_ker] at hx
      change DirectSum.map g (DirectSum.of A k x) = 0
      rw [DirectSum.map_of, hx, map_zero]
  obtain ⟨s, hs⟩ := h
  rw [← he, ← hs, AddMonoidHom.map_closure, AddSubgroup.fg_iff]
  exact ⟨_, rfl, s.finite_toSet.image ev⟩
