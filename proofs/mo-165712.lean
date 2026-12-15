import OMAStatements.S_mo_165712
import Mathlib

-- Problem: mo-165712
-- Upstream: https://mathoverflow.net/questions/165712
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_165712
open OMA.S_mo_165712

variable (R : F2Ring)

lemma first (f : Nat → R.Carrier) (m : Nat) :
    sumRange R (m + 1) f = R.add (f 0) (sumRange R m (fun i => f (i + 1))) := by
  induction m with
  | zero => simp only [sumRange, R.zero_add, R.add_comm (f 0)]
  | succ m ih => rw [sumRange, ih, R.add_assoc, sumRange]

lemma agree (m : Nat) (f g : Nat → R.Carrier) (h : ∀ i, i < m → f i = g i) :
    sumRange R m f = sumRange R m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumRange, sumRange, ih (fun i hi => h i (by omega)), h m (by omega)]

lemma stable (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat) :
    M.total k = M.vert k := by
  have hz (m : Nat) (hm : m ≤ k) :
      sumRange R m (fun i => R.mul (M.vert i) (trivialLineSW R (k - i))) = R.zero := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sumRange, ih (by omega), R.zero_add, show k - m = k - (m + 1) + 1 by omega,
        trivialLineSW, R.mul_comm, R.zero_mul]
  rw [M.bundle_split, whitneySum, sumRange, hz k le_rfl, R.zero_add, Nat.sub_self,
    trivialLineSW, R.mul_comm, R.one_mul]

lemma peel (w : Nat → R.Carrier) (d : Nat) :
    whitneySum R w w (d + 2) =
      whitneySum R (fun i => w (i + 1)) (fun i => w (i + 1)) d := by
  unfold whitneySum
  rw [sumRange, first R _ (d + 1), Nat.sub_zero, Nat.sub_self,
    R.mul_comm (w (d + 2)) (w 0), R.add_comm (R.mul (w 0) (w (d + 2))),
    R.add_assoc, R.add_self, R.add_comm, R.zero_add]
  apply agree
  intro i hi
  rw [show d + 2 - (i + 1) = d - i + 1 by omega]

lemma square (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r + 1) = R.zero ∧
    whitneySum R w w (2 * r) = R.mul (w r) (w r) := by
  induction r generalizing w with
  | zero =>
    simp only [Nat.mul_zero, whitneySum, sumRange, Nat.sub_zero, Nat.sub_self,
      R.zero_add, R.mul_comm (w 1) (w 0), R.add_self, and_self]
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by omega, Nat.mul_succ, peel, peel R w]
    exact ih (fun i => w (i + 1))

end OMA.Aux_mo_165712

theorem OMA.solution : type_of% @OMA.S_mo_165712.main := by
  refine ⟨OMA.Aux_mo_165712.stable, ?_, OMA.Aux_mo_165712.square, ?_⟩
  · intro R n M k hk
    rw [OMA.Aux_mo_165712.stable, M.vert_rank k hk]
  · intro R n M k
    unfold OMA.S_mo_165712.pontryaginMod2
    rw [show 4 * k = 2 * (2 * k) by omega, (OMA.Aux_mo_165712.square R M.total (2 * k)).2]
    refine ⟨rfl, ?_⟩
    intro hk
    rw [OMA.Aux_mo_165712.stable, M.vert_rank _ hk, R.zero_mul]
