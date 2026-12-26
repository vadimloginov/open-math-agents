import OMAStatements.S_mo_184328
import Mathlib
-- mo-184328
-- UTC: 2026-12-26T10:47:19Z
-- Source: 5a42c27a4558a9af01cf0585de82635bf91a0c44
-- Model: GPT-6
-- Greedy selection covers every orbit. The scan can have exponential delay.
-- Missing a uniform machine with polynomial delay.
open OMA.S_mo_184328

theorem OMA.partial_1 (n d : ℕ) :
    ∃ reps : List (PermTuple n d),
      (∀ s : PermTuple n d, ∃ t ∈ reps, SimConj s t) ∧
      reps.Pairwise (fun s t => ¬ SimConj s t) := by
  classical
  have scan (l : List (PermTuple n d)) :
      ∃ r : List (PermTuple n d), (∀ s ∈ l, ∃ t ∈ r, SimConj s t) ∧
        r.Pairwise (fun s t => ¬ SimConj s t) := by
    induction l with
    | nil => exact ⟨[], by simp⟩
    | cons x xs ih =>
      obtain ⟨r, hr, hp⟩ := ih
      by_cases h : ∃ t ∈ r, SimConj x t
      · exact ⟨r, List.forall_mem_cons.mpr ⟨h, hr⟩, hp⟩
      · refine ⟨x :: r, List.forall_mem_cons.mpr ⟨?_, ?_⟩,
          List.pairwise_cons.mpr ⟨fun y hy hxy => h ⟨y, hy, hxy⟩, hp⟩⟩
        · exact ⟨x, by simp, 1, fun i => by simp⟩
        · intro s hs
          obtain ⟨t, ht, hst⟩ := hr s hs
          exact ⟨t, List.mem_cons_of_mem _ ht, hst⟩
  obtain ⟨r, hr, hp⟩ := scan (Finset.univ.toList)
  exact ⟨r, fun s => hr s (by simp), hp⟩

theorem OMA.partial_2 {n d : ℕ} (s : PermTuple n d) :
    (record s).length = d * n * n + 1 := by
  simp [record, List.length_flatMap, mul_assoc]
