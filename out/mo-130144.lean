import OMAStatements.S_mo_130144
import Mathlib

-- ID: mo-130144
-- UTC: 2026-12-25T15:10:06Z
-- SHA: 1fb92b621ad9fe9d8c61334eec81451c14081265
-- Model: GPT-6

open OMA.S_mo_130144 Algebra

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_130144.main := by
  intro k K L ι _ _ _ _ _ _ _ v D hfin
  have sec (m : ℕ) {x : L} (hx : x ∈ sections k v D m) :
      x ∈ sections K v D m := by
    intro i hi
    apply hx i
    intro a
    rw [IsScalarTower.algebraMap_apply k K L]
    exact hi _
  have inc (m : ℕ) : imageField k (sections k v D m) ≤
      (imageField K (sections K v D m)).restrictScalars k := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨s, hs, t, ht, ht0, rfl⟩
    change s / t ∈ imageField K (sections K v D m)
    apply IntermediateField.subset_adjoin
    exact ⟨s, sec m hs, t, sec m ht, ht0, rfl⟩
  have bound (m : ℕ) : imageDim k (sections k v D m) ≤
      trdeg k K + imageDim K (sections K v D m) := by
    unfold imageDim
    rw [trdeg_add_eq k K]
    exact trdeg_le_of_injective (IntermediateField.inclusion (inc m))
      (IntermediateField.inclusion_injective _)
  refine ⟨bound, ?_, ?_⟩
  · rintro ⟨m, hm, hn, hd⟩
    refine ⟨m, hm, ?_, le_antisymm ?_ ?_⟩
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      exact (Submodule.ne_bot_iff _).mpr ⟨x, sec m hx, hx0⟩
    · exact trdeg_le_of_injective (imageField K (sections K v D m)).val
        Subtype.val_injective
    · rw [← trdeg_add_eq k K (A := L)] at hfin
      apply (Cardinal.add_le_add_iff_of_lt_aleph0
        (Cardinal.add_lt_aleph0_iff.mp hfin).1).mp
      rw [add_comm, add_comm _ (trdeg k K), trdeg_add_eq k K (A := L), ← hd]
      exact bound m
  · intro m h
    have hi := inc m
    rw [h] at hi
    exact top_unique fun x _ => hi (show x ∈ (⊤ : IntermediateField k L) from trivial)
