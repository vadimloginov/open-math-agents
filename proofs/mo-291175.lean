import OMAStatements.S_mo_291175
import Mathlib

-- Problem: mo-291175
-- Upstream: https://mathoverflow.net/questions/291175
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_291175
namespace OMA.Aux_mo_291175

lemma primeOf {p : ℕ} (h : IsPrimeNat p) : p.Prime :=
  Nat.prime_def_lt.mpr ⟨h.1, fun d hd e => (h.2 d e).resolve_right hd.ne⟩

lemma chooseEq (n k : ℕ) : natChoose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [natChoose]
  | succ n ih => cases k <;> simp [natChoose, Nat.choose_succ_succ, ih]

lemma noRoot (p : ℕ) (b : ℤ)
    (h : ∀ z : ZMod p, z * z + ↑b ≠ 0) (t : ℤ) :
    ¬ (p : ℤ) ∣ t * t - 0 * t + b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using h t

end OMA.Aux_mo_291175
open OMA.Aux_mo_291175

theorem OMA.solution : type_of% @OMA.S_mo_291175.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h := primeOf hp
    simp only [cyclotomicShiftCoeff, chooseEq, Nat.sub_add_cancel h.one_le,
      Nat.choose_self, Nat.zero_add, Nat.choose_one_right]
    refine ⟨trivial, fun j hj => h.dvd_choose_self (by omega) hj, trivial, ?_⟩
    exact Nat.not_dvd_of_pos_of_lt h.pos (by nlinarith [h.two_le])
  · intro p l hp hl ne
    have : Fact p.Prime := ⟨primeOf hp⟩
    have nd : ¬ p ∣ l := fun e => ne ((hl.2 p e).resolve_left (primeOf hp).ne_one)
    have nz := mt (ZMod.natCast_eq_zero_iff l p).mp nd
    refine ⟨nd, ↑((l : ZMod p)⁻¹).val, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff']
    simp [nz]
  · intro p n _ _ h
    generalize p ^ n = m at *
    have ne : (-1 : ℤ) % m ≠ 1 % (m : ℤ) := by
      rw [ne_eq, ← ZMod.intCast_eq_intCast_iff', ZMod.intCast_eq_intCast_iff_dvd_sub]
      norm_num
      intro e
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) e
      omega
    refine ⟨by simp, ne, ?_⟩
    rintro ⟨a,b,c,d⟩ det eq
    apply ne
    rw [← det]
    simp only [mat2Det, mat2Id, mat2Mod, Prod.mk.injEq,
      ← ZMod.intCast_eq_intCast_iff', Int.cast_mul, Int.cast_sub,
      Int.cast_one, Int.cast_zero] at eq ⊢
    simp [eq.1, eq.2.1, eq.2.2.1, eq.2.2.2]
  · intro p hp _ u hu
    have : Fact p.Prime := ⟨primeOf hp⟩
    simp only [ordInertiaMat, mat2Det, mat2Act, mat2Mod, Prod.mk.injEq, ne_eq,
      ← ZMod.intCast_eq_intCast_iff', ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_sub, Int.cast_mul, ZMod.intCast_mod, Int.cast_one,
      Int.cast_zero] at hu ⊢
    simp [hu]
    intro x
    rw [← sub_eq_zero, ← sub_one_mul, mul_eq_zero, sub_eq_zero]
    simp [hu]
  · intro p hp a b h
    have : Fact p.Prime := ⟨primeOf hp⟩
    specialize h 1
    simp only [ssInertiaMat, mat2Det, mat2Act, mat2Mod, Prod.mk.injEq,
      ← ZMod.intCast_eq_intCast_iff', ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_sub, Int.cast_mul, ZMod.intCast_mod, Int.cast_one,
      Int.cast_zero, Int.cast_neg] at h ⊢
    refine ⟨by ring, ?_⟩
    intro x y
    constructor
    · rintro ⟨hx, hy⟩
      have e : ((1 : ZMod p) * 1 - a * 1 + b) * y = 0 := by
        linear_combination -hx - hy
      have ey := (mul_eq_zero.mp e).resolve_left h
      exact ⟨by simpa [ey] using hx.symm, ey⟩
    · rintro ⟨hx, hy⟩
      simp [hx, hy]
  · exact ⟨noRoot 3 1 (by decide), noRoot 5 2 (by decide), noRoot 7 1 (by decide)⟩
  · intro p hp a
    have : Fact p.Prime := ⟨primeOf hp⟩
    simp only [frobPoly, ne_eq, ← ZMod.intCast_eq_intCast_iff',
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, Int.cast_zero, add_zero]
    have fac (x : ZMod p) : x * x - (a : ZMod p) * x = x * (x - a) := by ring
    simp only [fac, mul_eq_zero]
    exact ⟨fun _ => trivial, fun ha => by simp [ha], fun ha => by simp [ha]⟩
  · decide
