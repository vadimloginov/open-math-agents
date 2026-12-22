import OMAStatements.S_mo_176900
import Mathlib
-- ID: mo-176900
-- UTC: 2026-12-22T21:15:10Z
-- SHA: 848dbb29516757cd356b488decb2950df866d8f9
-- Model: GPT-6
-- Remaining: construct an effective family of order sentences whose truth
-- in Degree is extensional in the program and distinguishes two programs.
open OMA.S_mo_176900 FirstOrder Nat.Partrec
local instance : Language.order.Structure Degree := Language.orderStructure Degree
local instance : Encodable (Σ n, Language.order.Functions n) := by
  change Encodable (Σ _ : ℕ, Empty)
  infer_instance

local instance : Encodable (Σ n, Language.order.Relations n) :=
  Encodable.ofEquiv Unit (Equiv.ofUnique _ _)

theorem OMA.partial_1 : Function.Injective sentenceCode := by
  intro p q h
  unfold sentenceCode at h
  have he : (⟨0,p⟩ : Σ n, Language.order.BoundedFormula Empty n) = ⟨0,q⟩ :=
    Language.BoundedFormula.listEncode_sigma_injective (Encodable.encode_injective h)
  exact eq_of_heq (Sigma.mk.inj he).2

theorem OMA.partial_2 (s : Code → Language.order.Sentence)
    (eff : Computable fun c => sentenceCode (s c))
    (ext : ∀ a b : Code, a.eval = b.eval →
      (s a ∈ Language.order.completeTheory Degree ↔ s b ∈ Language.order.completeTheory Degree))
    (yes no : Code) (hy : s yes ∈ Language.order.completeTheory Degree)
    (hn : s no ∉ Language.order.completeTheory Degree) :
    ¬ ComputablePred (fun n : ℕ =>
      ∃ φ ∈ Language.order.completeTheory Degree, sentenceCode φ = n) := by
  rintro ⟨d,h⟩
  let C := {c : Code | s c ∈ Language.order.completeTheory Degree}
  have hc : ComputablePred fun c => c ∈ C := by
    have H : ComputablePred (fun c : Code =>
        ∃ φ ∈ Language.order.completeTheory Degree, sentenceCode φ = sentenceCode (s c)) :=
      ⟨fun c => d (sentenceCode (s c)), h.comp eff⟩
    apply H.of_eq
    intro c
    constructor
    · rintro ⟨φ,hφ,e⟩
      rw [OMA.partial_1 e] at hφ
      exact hφ
    · exact fun h => ⟨s c,h,rfl⟩
  rcases (ComputablePred.rice₂ C ext).mp hc with h0 | h1
  · exact Set.nonempty_iff_ne_empty.mp (show C.Nonempty from ⟨yes,hy⟩) h0
  · exact hn (show no ∈ C by rw [h1]; trivial)
