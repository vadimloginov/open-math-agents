import OMAStatements.S_mo_247014
import Mathlib

-- Problem: mo-247014
-- Upstream: https://mathoverflow.net/questions/247014
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_247014
open OMA.S_mo_247014

lemma bound {p n i j : Nat} (hp : IsPrimeNat p)
    (hi : PadicVal p n i) (hj : PadicVal p n j) : j ≤ i := by
  obtain ⟨a, rfl, ha⟩ := hi
  obtain ⟨b, hb, _⟩ := hj
  by_contra! h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from h)
  rw [hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hb
  have pos : 0 < p := lt_of_lt_of_le (by decide : 0 < 2) hp.1
  apply ha
  exact ⟨p ^ d * b, Nat.eq_of_mul_eq_mul_left (pow_pos pos i) (by
    simpa only [mul_assoc] using hb)⟩

lemma unique {p n i j : Nat} (hp : IsPrimeNat p)
    (hi : PadicVal p n i) (hj : PadicVal p n j) : i = j :=
  le_antisymm (bound hp hj hi) (bound hp hi hj)

lemma product {p a b i j : Nat} (hp : IsPrimeNat p)
    (ha : PadicVal p a i) (hb : PadicVal p b j) : PadicVal p (a * b) (i + j) := by
  obtain ⟨x, rfl, hx⟩ := ha
  obtain ⟨y, rfl, hy⟩ := hb
  refine ⟨x * y, by rw [pow_add, mul_mul_mul_comm], fun h => ?_⟩
  exact (hp.2 x y h).elim hx hy

lemma disc {p : Nat} (X : EllipticSSK3 p) :
    X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
      listProd X.fiberDiscs * X.regNum := by
  rw [X.index_disc_formula, mul_assoc, X.orth_height_formula]
  simp only [mul_assoc]

lemma power {p : Nat} (hp : IsPrimeNat p) (k : Nat) : PadicVal p (p ^ k) k := by
  refine ⟨1, (mul_one _).symm, fun h => ?_⟩
  have := Nat.le_of_dvd Nat.one_pos h
  have := hp.1
  omega

lemma formula {p : Nat} (hp : IsPrimeNat p) (X : EllipticSSK3 p)
    {t r a b : Nat} (ht : PadicVal p (listProd X.fiberDiscs) t)
    (hr : PadicVal p X.torsOrder r) (ha : PadicVal p X.regNum a)
    (hb : PadicVal p X.regDen b) :
    2 * X.sigma + 2 * r + b = t + a := by
  have h := product hp (product hp (product hp hr hr) (power hp (2 * X.sigma))) hb
  rw [disc X] at h
  have := unique hp h (product hp ht ha)
  omega

end OMA.Aux_mo_247014

open OMA.S_mo_247014 OMA.Aux_mo_247014

theorem OMA.solution : type_of% @OMA.S_mo_247014.main := by
  refine ⟨fun _ _ _ _ => unique, fun _ _ _ _ _ => product, ?_, ?_, ?_, ?_⟩
  · intro p X
    exact ⟨by have := X.shioda_tate_rank; omega, disc X⟩
  · intro p hp X t r a b ht hr ha hb
    have h := formula hp X ht hr ha hb
    exact ⟨h, by omega⟩
  · intro p hp X t r ha hb ht hr
    have h : PadicVal p 1 0 := by simpa using power hp 0
    simpa using formula hp X ht hr (ha.symm ▸ h : PadicVal p X.regNum 0)
      (hb.symm ▸ h : PadicVal p X.regDen 0)
  · refine ⟨⟨1, by decide, [16, 4], [4, 4], 0, 2, 4, 1, 1, rfl, rfl, rfl⟩,
      ⟨1, by decide, [6, 6, 6], [3, 3, 3], 2, 3, 3, 3, 1, rfl, rfl, rfl⟩, ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
