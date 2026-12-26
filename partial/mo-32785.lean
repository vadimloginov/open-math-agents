import OMAStatements.S_mo_32785
import Mathlib
-- ID: mo-32785
-- UTC: 2026-12-26T17:48:16Z
-- Source: 906386364f23d861fd8f8c45a28e5be68275bdee
-- Model: GPT-6
-- The equality gives countably many separating functionals. Grothendieck
-- makes their norm-closed convex hull weak-star sequentially closed.
-- What is missing is a way to deduce reflexivity without separability.
open OMA.S_mo_32785 Filter Topology

theorem OMA.partial_1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : cylindrical E = borel E) :
    ∃ S : Set (StrongDual ℝ E), S.Countable ∧
      ∀ x : E, (∀ f ∈ S, f x = 0) → x = 0 := by
  classical
  let M : MeasurableSpace E := {
    MeasurableSet' := fun A => ∃ S : Set (StrongDual ℝ E), S.Countable ∧
      ∀ x y : E, (∀ f ∈ S, f x = f y) → (x ∈ A ↔ y ∈ A)
    measurableSet_empty := ⟨∅, Set.countable_empty, by simp⟩
    measurableSet_compl := by
      rintro A ⟨S, hs, H⟩
      exact ⟨S, hs, fun x y hxy => not_congr (H x y hxy)⟩
    measurableSet_iUnion := by
      intro A hA
      choose S hs H using hA
      refine ⟨⋃ n, S n, Set.countable_iUnion hs, ?_⟩
      intro x y hxy
      simp only [Set.mem_iUnion]
      exact exists_congr fun n => H n x y fun f hf => hxy f (Set.mem_iUnion_of_mem n hf) }
  have le : borel E ≤ M := by
    rw [← h]
    apply iSup_le
    intro f A hA
    obtain ⟨B, _, rfl⟩ := hA
    refine ⟨{f}, Set.countable_singleton _, ?_⟩
    intro x y hxy
    simp only [Set.mem_preimage, hxy f (Set.mem_singleton f)]
  have hz : @MeasurableSet E (borel E) ({0} : Set E) := by
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    exact isClosed_singleton.measurableSet
  obtain ⟨S, hs, H⟩ := le _ hz
  refine ⟨S, hs, fun x hx => ?_⟩
  exact (H x 0 (fun f hf => (hx f hf).trans (map_zero f).symm)).mpr rfl

theorem OMA.partial_2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hg : IsGrothendieck E) (C : Set (StrongDual ℝ E)) (hc : Convex ℝ C)
    (hcl : IsClosed C) (u : ℕ → StrongDual ℝ E) (hu : ∀ n, u n ∈ C)
    (g : StrongDual ℝ E) (hl : ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (g x))) :
    g ∈ C := by
  by_contra hn
  obtain ⟨φ, a, hb, ha⟩ := geometric_hahn_banach_closed_point hc hcl hn
  have hw := hg (fun n => u n - g) (fun x => by
    simpa using (hl x).sub (tendsto_const_nhds (x := g x))) φ
  have ht : Tendsto (fun n => φ (u n)) atTop (𝓝 (φ g)) := by
    simpa using hw.add (tendsto_const_nhds (x := φ g))
  exact ha.not_ge (le_of_tendsto ht (Eventually.of_forall fun n => (hb _ (hu n)).le))
