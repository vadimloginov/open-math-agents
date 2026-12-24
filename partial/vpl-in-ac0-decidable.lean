import OMAStatements.S_vpl_in_ac0_decidable
import Mathlib
-- ID: vpl-in-ac0-decidable
-- UTC: 2026-12-24T10:56:56Z
-- SHA: 03d52b26252d990eb8a43fc310a1244816458057
-- Model: GPT-6
-- The constant algorithm covers unary alphabets. Larger alphabets need a general decision procedure.
open OMA.S_vpl_in_ac0_decidable

theorem OMA.partial_1 :
    ∃ f : EncDVPA → Bool, Computable f ∧ ∀ A : EncDVPA,
      A.alphaSize ≤ 1 → ValidDVPA A → (f A = true ↔ InAC0 A) := by
  classical
  refine ⟨fun _ => true, Computable.const _, ?_⟩
  intro A ha _
  refine iff_of_true rfl ?_
  have unique : ∀ l r, validLetter A l → validLetter A r → l = r := by
    unfold EncDVPA.alphaSize at ha
    intro l r hl hr
    cases l <;> cases r <;>
      simp only [validLetter, EncDVPA.numCalls, EncDVPA.numRet, EncDVPA.numInt] at hl hr <;>
      first | omega | (congr 1 <;> omega)
  refine ⟨0, 1, ?_⟩
  intro n
  let P := ∃ w : List VPLetter, w.length = n ∧ (∀ l ∈ w, validLetter A l) ∧ dvpaAccepts A w = true
  refine ⟨⟨[.const (decide P)], 0⟩, by rfl, ?_, ?_⟩
  · simp [circuitSize, gateFanIn]
  intro w hw vw
  change decide P = dvpaAccepts A w
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, vu, h⟩
    have e : u = w := by
      apply List.ext_getElem (hu.trans hw.symm)
      intro i hi hj
      exact unique _ _ (vu _ (List.getElem_mem hi)) (vw _ (List.getElem_mem hj))
    exact e ▸ h
  · exact fun h => ⟨w, hw, vw, h⟩

#print axioms OMA.partial_1
