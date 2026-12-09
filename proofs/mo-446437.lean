import OMAStatements.S_mo_446437
import Mathlib

-- Problem: mo-446437
-- Upstream: https://mathoverflow.net/questions/446437
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Polynomial

namespace OMA.Aux446437

theorem solv_of_natDegree_le_three (p : ℚ[X]) (hp : p.natDegree ≤ 3) :
    Group.IsSolvable p.Gal := by
  have : Fact (map (algebraMap ℚ ℂ) p).Splits := ⟨IsAlgClosed.splits _⟩
  have hinj := Polynomial.Gal.galActionHom_injective p ℂ
  have hcard : Nat.card (p.rootSet ℂ) ≤ 3 := by
    rw [Nat.card_coe_set_eq]; exact (ncard_rootSet_le p ℂ).trans hp
  have hZ : IsZGroup (Equiv.Perm (p.rootSet ℂ)) := by
    apply IsZGroup.of_squarefree
    rw [Nat.card_perm]
    have h6 : Squarefree (6 : ℕ) := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.squarefree_mul_iff]
      exact ⟨by norm_num, Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
    interval_cases Nat.card (p.rootSet ℂ) <;> simp [Nat.factorial]
    · exact Nat.prime_two.prime.squarefree
    · exact h6
  have : IsZGroup p.Gal := IsZGroup.of_injective hinj
  infer_instance

theorem solv_mul (q r : ℚ[X]) (hq : q.natDegree ≤ 3) (hr : r.natDegree ≤ 3) :
    Group.IsSolvable (q * r).Gal :=
  gal_mul_isSolvable (solv_of_natDegree_le_three q hq) (solv_of_natDegree_le_three r hr)

end OMA.Aux446437

theorem OMA.solution : type_of% @OMA.S_mo_446437.main := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728) : ℚ[X]) =
        (X ^ 2 + 1881 * X + 9280874) * (X ^ 3 - 1886 * X ^ 2 - 5733268 * X + 28288005272) := by
      ring
    rw [h]
    apply OMA.Aux446437.solv_mul <;> compute_degree!
  · have h : (X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]) =
        (X ^ 2 - 82 * X + 14641) * (X ^ 3 + 62 * X ^ 2 - 9407 * X - 1679616) := by
      ring
    rw [h]
    apply OMA.Aux446437.solv_mul <;> compute_degree!
  · have h : (X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]) =
        (X ^ 2 + 15 * X + 900) * (X ^ 3 - 25 * X ^ 2 - 500 * X + 30000) := by
      ring
    rw [h]
    apply OMA.Aux446437.solv_mul <;> compute_degree!

