import OMAStatements.S_levine_homogeneous_limit
import Mathlib
-- ID: levine-homogeneous-limit
-- UTC: 2026-12-23T20:39:37Z
-- SHA: da23f95129fa43f134fd2874c80e3bf8c9af4b61
-- Model: GPT-6
open OMA.S_levine_homogeneous_limit
-- The signed first moment gives the next length. Convergence of normalized moments remains open.
theorem OMA.partial_1 (w : FreeGroup ℤ) (n : ℕ) :
    levineNumber w (n + 1) =
      ((levineOp^[n] w).toWord.map fun p => if p.2 then p.1 else -p.1).sum := by
  let F := FreeGroup.lift (fun _ : ℤ => Multiplicative.ofAdd (1 : ℤ))
  have len (u : FreeGroup ℤ) : wordLength u = (F u).toAdd := by
    unfold wordLength
    conv_rhs => rw [← FreeGroup.mk_toWord (x := u)]
    unfold F
    rw [FreeGroup.lift_mk]
    generalize u.toWord = l
    induction l with
    | nil => simp
    | cons p l ih => cases p with
      | mk b s => cases s <;> simp [ih]
  have aux (l : List (ℤ × Bool)) (z : ℤ) :
      (F (bar (gammaAux z l))⁻¹).toAdd =
        (l.map fun p => if p.2 then p.1 else -p.1).sum := by
    induction l generalizing z with
    | nil => simp [gammaAux]
    | cons p l ih =>
      have h (t : ℤ) : F (bar (FreeGroup.of t)) = Multiplicative.ofAdd (-1 : ℤ) := by
        simp [F, bar]
      simp only [map_inv, toAdd_inv] at ih
      rcases p with ⟨b, _ | _⟩ <;>
        simp [gammaAux, h, ih] <;> ring
  unfold levineNumber
  rw [Function.iterate_succ_apply', len]
  exact aux _ 1
#print axioms OMA.partial_1
