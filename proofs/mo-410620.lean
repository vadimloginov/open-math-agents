import OMAStatements.S_mo_410620
import Mathlib

-- Problem: mo-410620
-- Upstream: https://mathoverflow.net/questions/410620
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_410620

lemma expansion {A : Type} [CommRing A] (v d : A) (n : ℕ) :
    ∃ b : A, (1 + v*d)^n = 1 + v*(n:A)*d + v^2*b := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b*(1+v*d) + n*d^2, ?_⟩
    rw [pow_succ, h, Nat.cast_succ]
    ring

lemma liftRoot {A : Type} [CommRing A] {n : ℕ} (hn : IsUnit (n : A))
    {v : A} (hv : IsNilpotent v) : ∃ y : A, IsUnit y ∧ y ^ n = 1 + v := by
  obtain ⟨m, hm⟩ := hv
  have he : v^(m+1) = 0 := by rw [pow_succ, hm, zero_mul]
  clear hm
  induction m generalizing v with
  | zero =>
    simp only [zero_add, pow_one] at he
    exact ⟨1, isUnit_one, by simp [he]⟩
  | succ m ih =>
    let d : A := ↑hn.unit⁻¹
    have hd : (n:A)*d = 1 := hn.unit.mul_inv
    obtain ⟨b,hb⟩ := expansion v d n
    rw [mul_assoc v, hd, mul_one] at hb
    have hu : IsUnit (1 + v*d) := IsNilpotent.isUnit_one_add
      ⟨m+2, by rw [mul_pow, he, zero_mul]⟩
    let e : A := ↑(hu.pow n).unit⁻¹
    have hi : (1+v*d)^n * e = 1 := (hu.pow n).unit.mul_inv
    have hw : (v^2 * (-b*e))^(m+1) = 0 := by
      rw [mul_pow, ← pow_mul, show 2*(m+1) = m+1+1+m by omega, pow_add, he, zero_mul, zero_mul]
    obtain ⟨z,hz,h⟩ := ih hw
    refine ⟨(1+v*d)*z, hu.mul hz, ?_⟩
    rw [mul_pow, h]
    calc
      _ = (1+v*d)^n - v^2*b*((1+v*d)^n*e) := by ring
      _ = _ := by rw [hi, mul_one, hb, add_sub_cancel_right]

end OMA.Aux_mo_410620

open Polynomial OMA.S_mo_410620 OMA.Aux_mo_410620

theorem OMA.solution : type_of% @OMA.S_mo_410620.main := by
  refine ⟨?_, @fun _ _ _ _ hn _ hv => liftRoot hn hv, ?_, ?_, ?_⟩
  · intro R _ u
    obtain ⟨h,h'⟩ := coeff_isUnit_isNilpotent_of_isUnit u.isUnit
    exact ⟨h, fun i hi => h' i (by omega)⟩
  · intro R _ n hn h roots u
    obtain ⟨hr,ht⟩ := coeff_isUnit_isNilpotent_of_isUnit u.isUnit
    obtain ⟨c,hc⟩ := roots _ hr
    let r := C (u.val.coeff 0)
    have hur : IsUnit r := hr.map C
    let d : Polynomial R := ↑hur.unit⁻¹
    have hd : r*d = 1 := hur.unit.mul_inv
    have hv : IsNilpotent (u.val - r) := by
      apply Polynomial.isNilpotent_iff.mpr
      intro i
      by_cases hi : i = 0
      · simp [hi,r]
      · simpa [r,coeff_C,hi] using ht i hi
    obtain ⟨m,hm⟩ := hv
    have h' : IsUnit (n : Polynomial R) := by simpa using h.map (C : R →+* Polynomial R)
    obtain ⟨y,_,hy⟩ := liftRoot h' (v := (u.val-r)*d) ⟨m, by rw [mul_pow,hm,zero_mul]⟩
    have he : (C c*y)^n = u.val := by
      rw [mul_pow, ← map_pow, hc, hy]
      change r * (1 + (u.val-r)*d) = u.val
      linear_combination (u.val-r)*hd
    have hw := (isUnit_pow_iff (a := C c*y) (show n ≠ 0 by omega)).mp (he.symm ▸ u.isUnit : IsUnit ((C c*y)^n))
    exact ⟨hw.unit, Units.ext he⟩
  · intro p hp k _ _ _
    let _ : Fact p.Prime := ⟨hp⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [artinSchreierPoly, derivative_X_pow]
    · intro f a
      have ha : (a:k)^p = (a:k) := map_natCast (frobenius k p) a
      rw [add_pow_char, ← map_pow, ha]
      ring
    · intro f h
      have h₂ := hp.two_le
      by_cases hz : f.natDegree = 0
      · have hb := natDegree_sub_le (f^p) f
        rw [h, natDegree_X, natDegree_pow, hz] at hb
        simp at hb
      · have bound := Nat.mul_le_mul_right f.natDegree h₂
        have hl : f.natDegree < (f^p).natDegree := by
          rw [natDegree_pow]
          omega
        have he := natDegree_sub_eq_left_of_natDegree_lt hl
        rw [h, natDegree_X, natDegree_pow] at he
        omega
  · intro p P₁ P₀ _ _ f hf G _ _ hg
    obtain ⟨hi,hs⟩ := hf G hg
    have sur : Function.Surjective (pullbackConjHom (G := G) f) := by
      intro q
      obtain ⟨φ,rfl⟩ := Quotient.exists_rep q
      obtain ⟨ψ,rfl⟩ := hs φ
      exact ⟨Quotient.mk (conjSetoid P₀ G) ψ, rfl⟩
    refine ⟨⟨?_,sur⟩, ?_⟩
    · intro a b
      obtain ⟨φ,rfl⟩ := Quotient.exists_rep a
      obtain ⟨ψ,rfl⟩ := Quotient.exists_rep b
      intro h
      obtain ⟨g,hg'⟩ := Quotient.exact h
      have he : ψ = (MulAut.conj g).toMonoidHom.comp φ :=
        hi (MonoidHom.ext fun x => hg' x)
      exact Quotient.sound ⟨g, fun x => by rw [he]; rfl⟩
    · intro h
      constructor
      intro a b
      obtain ⟨x,rfl⟩ := sur a
      obtain ⟨y,rfl⟩ := sur b
      apply congrArg
      obtain ⟨φ,rfl⟩ := Quotient.exists_rep x
      obtain ⟨ψ,rfl⟩ := Quotient.exists_rep y
      have he : φ = ψ := MonoidHom.ext fun t => by rw [h.elim t 1, map_one, map_one]
      rw [he]
