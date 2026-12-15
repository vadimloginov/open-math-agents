import OMAStatements.S_mo_254433
import Mathlib

-- Problem: mo-254433
-- Upstream: https://mathoverflow.net/questions/254433
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_254433

namespace OMA.Aux_mo_254433

variable {G : GaloisGroup} {p : Nat}

theorem mapNat {M N : GaloisAbModule G} (f : GaloisAbHom M N)
    (k : Nat) (x : M.Carrier) :
    f.toFun (nsmul M k x) = nsmul N k (f.toFun x) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih => rw [nsmul, f.map_add, ih, nsmul]

theorem sumNat (M : GaloisAbModule G) (a b : Nat) (x : M.Carrier) :
    nsmul M (a + b) x = M.add (nsmul M a x) (nsmul M b x) := by
  induction b with
  | zero =>
      rw [Nat.add_zero, M.add_comm]
      exact (M.zero_add _).symm
  | succ b ih =>
      rw [Nat.add_succ, nsmul, ih, M.add_assoc]
      rfl

theorem prodNat (M : GaloisAbModule G) (a b : Nat) (x : M.Carrier) :
    nsmul M (a * b) x = nsmul M b (nsmul M a x) := by
  induction b with
  | zero => rw [Nat.mul_zero, nsmul, nsmul]
  | succ b ih =>
      rw [Nat.mul_succ, sumNat, ih]
      rfl

theorem cancelP (A : EtalePDivGroup G p) (x : (tateModule A).Carrier)
    (h : nsmul (tateModule A) p x = (tateModule A).zero) :
    x = (tateModule A).zero := by
  apply Subtype.ext
  funext n
  change x.val n = (A.level n).zero
  apply A.incl_inj n
  rw [(A.incl n).map_zero, ← x.property n, A.incl_proj]
  exact (mapNat (tateEval A (n + 1)) p x).symm.trans
    (congrArg (tateEval A (n + 1)).toFun h)

end OMA.Aux_mo_254433

open OMA.Aux_mo_254433

theorem OMA.solution : type_of% @OMA.S_mo_254433.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G p A
    rfl
  · intro G p A B C ψ φ
    rfl
  · intro G p A B e
    refine ⟨⟨tateMap e.toHom, tateMap e.invHom, ?_, ?_⟩, rfl, rfl⟩
    · intro x
      exact Subtype.ext (funext fun n => e.left_inv n (x.val n))
    · intro y
      exact Subtype.ext (funext fun n => e.right_inv n (y.val n))
  · intro G p A m x h
    induction m with
    | zero =>
      rw [Nat.pow_zero] at h
      change (tateModule A).add (tateModule A).zero x = _ at h
      rwa [(tateModule A).zero_add] at h
    | succ m ih =>
      rw [Nat.pow_succ, prodNat] at h
      exact ih (cancelP A _ h)
  · intro G p A B φ n x
    exact ⟨(mapNat (tateEval A n) (p ^ n) x).trans (A.killed_by_pow n _), rfl⟩
