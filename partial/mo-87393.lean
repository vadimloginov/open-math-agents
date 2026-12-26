import OMAStatements.S_mo_87393
-- ID: mo-87393
-- UTC: 2026-12-26T19:13:43Z
-- SHA: a4194327e181ab83e0b6d97964978e66f208f236
-- Model: GPT-6
-- Encoding by ordered tetrahedra gives exp(O(N log N)).
-- An exponential bound with a fixed base remains open here.
open OMA.S_mo_87393

theorem OMA.partial_1 (N : ℕ) :
    count N ≤ ∑ v ∈ Finset.range (4*N+1), (v^4)^N := by
  classical
  apply Finset.sum_le_sum
  intro v _
  refine le_trans (Nat.card_le_card_of_surjective (Quot.mk _) Quot.mk_surjective) ?_
  have enc (K : ComplexesWithCounts N v) :
      ∃ f : Fin N → Fin 4 → Fin v, ∀ s, s ∈ K.val ↔
        ∃ i, (s : Set (Fin v)) ⊆ Set.range (f i) := by
    let T := {s : Finset (Fin v) // s ∈ K.val ∧ s.card = 4}
    have h : Nat.card T = N := K.property.2
    let e : Fin N ≃ T := (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact h)).symm
    let g (i : Fin N) : Fin 4 ≃ ↥(e i).val :=
      (Fintype.equivFinOfCardEq (by simp [(e i).property.2])).symm
    refine ⟨fun i j => (g i j).val, fun s => ⟨fun hs => ?_, ?_⟩⟩
    · obtain ⟨t, ht, sub, hc⟩ := K.property.1.1.2.2.2.1 s hs
      obtain ⟨i, hi⟩ := e.surjective ⟨t, ht, hc⟩
      refine ⟨i, fun x hx => ?_⟩
      have hx' : x ∈ (e i).val := by rw [hi]; exact sub hx
      exact ⟨(g i).symm ⟨x,hx'⟩, by simp⟩
    · rintro ⟨i, hi⟩
      apply K.property.1.1.2.1 _ (e i).property.1 s
      intro x hx
      obtain ⟨j, rfl⟩ := hi hx
      exact (g i j).property
  choose f hf using enc
  have inj : Function.Injective f := by
    intro K L h
    apply Subtype.ext
    ext s
    rw [hf K, hf L, h]
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective f inj
#print axioms OMA.partial_1
