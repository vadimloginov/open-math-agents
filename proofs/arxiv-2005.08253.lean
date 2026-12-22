import OMAStatements.S_arxiv_2005_08253
import Mathlib

-- ID: arxiv-2005.08253
-- UTC: 2026-12-22T15:47:43Z
-- SHA: d5251726982425b83f121d829a5262dce80ee0ab
-- Model: GPT-6

open Matrix OMA.S_arxiv_2005_08253

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08253.main := by
  intro K inst α
  let f (v : Fin 8 → K) : Fin 8 → K :=
    ![v 0 - α * v 1, v 1, v 2, v 3 - α * (v 4 - (v 0 - α * v 1)),
      v 4 - (v 0 - α * v 1), v 5, v 6 - α * v 7, v 7]
  let g (w : Fin 8 → K) : Fin 8 → K :=
    ![w 0 + α * w 1, w 1, w 2, w 3 + α * w 4,
      w 4 + w 0, w 5, w 6 + α * w 7, w 7]
  let P : (Fin 8 → K) ≃ₗ[K] (Fin 8 → K) :=
    { toFun := f
      invFun := g
      left_inv := by
        intro v
        funext i
        fin_cases i <;> simp [f, g]
      right_inv := by
        intro w
        funext i
        fin_cases i <;> simp [f, g]
      map_add' := by
        intro v w
        funext i
        fin_cases i <;> simp [f] <;> ring
      map_smul' := by
        intro c v
        funext i
        fin_cases i <;> simp [f] <;> ring }
  refine ⟨P, ?_⟩
  intro x t v
  change restricted α x t *ᵥ f v = _
  funext i
  fin_cases i <;> simp [restricted, reduced, mulVec, dotProduct, Fin.sum_univ_succ, f] <;> ring
