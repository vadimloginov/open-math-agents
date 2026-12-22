import OMAStatements.S_mo_203236
import Mathlib
-- ID: mo-203236
-- UTC: 2026-12-22T18:51:35Z
-- SHA: 2e6f74787fe502d5d18dff7d8f67161c0180a8d4
-- Model: GPT-6

open OMA.S_mo_203236

theorem OMA.solution : type_of% @OMA.S_mo_203236.main := by
  refine ⟨⟨contMDiff_subtype_val, contMDiff_const, contMDiff_const⟩, ?_, ?_⟩
  · intro E _ _ _ Y _ _ _ _ f hf h
    have hc : ∀ x : ℝ, f x = f 1 := by
      intro x
      have hs : ({0}ᶜ : Set ℝ) ⊆ {y | f y = f 1} := fun y hy => h ⟨y, hy⟩
      exact closure_minimal hs (isClosed_eq hf.continuous continuous_const)
        (dense_compl_singleton (0 : ℝ) x)
    refine ⟨fun _ => f 1, ⟨contMDiff_const, hc⟩, ?_⟩
    intro g hg
    funext p
    rw [Subsingleton.elim p (0 : Pt)]
    exact (hg.2 1).symm
  · refine ⟨fun x => if x = 0 then true else false, ?_, ?_, ?_⟩
    · intro n p _
      exact Set.mem_univ _
    · intro u
      have hu : (u : ℝ) ≠ 0 := u.property
      simp [hu]
    · rintro ⟨g, hg⟩
      have he := (hg 0).trans (hg 1).symm
      simp at he
