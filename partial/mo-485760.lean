import OMAStatements.S_mo_485760
import Mathlib
-- ID: mo-485760
-- UTC: 2026-12-25T20:30:15Z
-- SHA: cdd34c735c3b1429ba2be56e678093c69942e43c
-- Model: GPT-6
-- Remaining case: nontrivial homotopy classes of loops based at the identity.
open OMA.S_mo_485760
open scoped Matrix unitInterval

theorem OMA.partial_1 (g : ℕ) (p : Paths g) (hp : p.val 1 ≠ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : TildeGamma g →* H),
      f ((homotopyCon g).mk' p) ≠ 1 := by
  let m : GL (Idx g) ℤ →* GL (Idx g) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)
  have inj : Function.Injective m := by
    intro A B h
    apply Units.ext
    ext i j
    have e := congrArg (fun M : GL (Idx g) ℝ => M.val i j) h
    change (A.val i j : ℝ) = (B.val i j : ℝ) at e
    exact_mod_cast e
  have he (q : Paths g) : ∃ A, m A = (q.val 1).val := q.property.2
  choose a ha using he
  let b : Paths g →* GL (Idx g) ℤ :=
    { toFun := a
      map_one' := inj (by rw [ha, map_one m]; rfl)
      map_mul' := fun x y => inj (by rw [ha, map_mul, ha, ha]; rfl) }
  have rel : homotopyCon g ≤ Con.ker b := by
    intro x y h
    change a x = a y
    apply inj
    rw [ha, ha]
    exact congrArg Subtype.val (ContinuousMap.HomotopicRel.fst_eq_snd
      (show x.val.HomotopicRel y.val {0, 1} from h) (by simp : (1 : I) ∈ ({0, 1} : Set I)))
  let B := (homotopyCon g).lift b rel
  have ne : a p ≠ 1 := by
    intro e
    apply hp
    apply Subtype.ext
    rw [← ha, e, map_one]
    rfl
  obtain ⟨i,j,hij⟩ : ∃ i j, (a p).val i j ≠ (1 : GL (Idx g) ℤ).val i j := by
    by_contra! h
    exact ne (Units.ext (Matrix.ext h))
  let d := (a p).val i j - (1 : GL (Idx g) ℤ).val i j
  let n := d.natAbs + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let r : GL (Idx g) ℤ →* GL (Idx g) (ZMod n) := Matrix.GeneralLinearGroup.map (Int.castRingHom _)
  refine ⟨GL (Idx g) (ZMod n), inferInstance, inferInstance, r.comp B, ?_⟩
  change r (a p) ≠ 1
  intro e
  have h := congrArg (fun M : GL (Idx g) (ZMod n) => M.val i j) (e.trans (map_one r).symm)
  change ((a p).val i j : ZMod n) = ((1 : GL (Idx g) ℤ).val i j : ZMod n) at h
  have hz : (d : ZMod n) = 0 := by rw [show d = (a p).val i j - (1 : GL (Idx g) ℤ).val i j from rfl, Int.cast_sub, h, sub_self]
  have hd := Int.natAbs_le_of_dvd_ne_zero ((CharP.intCast_eq_zero_iff (ZMod n) n d).mp hz)
    (sub_ne_zero.mpr hij)
  exact Nat.not_succ_le_self _ hd
