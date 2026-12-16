import OMAStatements.S_mo_325090
import Mathlib

-- Problem: mo-325090
-- Upstream: https://mathoverflow.net/questions/325090
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_325090
open OMA.S_mo_325090

abbrev V := ZMod 2 × ZMod 2

def vec (x : CuspRep) : V := (x.val.1, x.val.2)
def symb (x y : CuspRep) : V := vec x - vec y

lemma nz (x : CuspRep) : vec x ≠ 0 := by
  obtain ⟨u,v,h⟩ := x.property
  have e := congrArg (Int.cast : ℤ → ZMod 2) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one] at e
  intro hz
  have a : (x.val.1 : ZMod 2) = 0 := congrArg Prod.fst hz
  have b : (x.val.2 : ZMod 2) = 0 := congrArg Prod.snd hz
  simp [a,b] at e

lemma same (x y : CuspRep) (h : sameCusp x y) : vec x = vec y := by
  have aux : ∀ a b : V, a ≠ 0 → b ≠ 0 → a.1 * b.2 = a.2 * b.1 → a = b := by decide
  apply aux _ _ (nz x) (nz y)
  unfold sameCusp at h
  simpa [vec] using congrArg (Int.cast : ℤ → ZMod 2) h

lemma symbol : IsSymbol symb := by
  constructor
  · intro x x' y y' h k
    unfold symb
    rw [same _ _ h, same _ _ k]
  · intro x y z
    unfold symb
    abel
  · intro a b c d h x y
    ext <;> simp [symb, vec, transformCusp, transform] <;> ring

def effect (p : ℕ) (a b c d : ZMod 2) (x : V) : V :=
  if p = 2 ∧ transform a b c d x ≠ 0 then 0 else x

lemma adj (p : ℕ) (hp : p.Prime) (a b c d : ℤ)
    (det : a*d-b*c = p) (h : a*d-b*c ≠ 0) (x : CuspRep) :
    transform (d : ZMod 2) (-↑b) (-↑c) a (vec (imageCusp a b c d h x)) =
      effect p a b c d (vec x) := by
  let v := transform a b c d x.val
  let g := Int.gcd v.1 v.2
  let y := imageCusp a b c d h x
  have h₁ : y.val.1 * (g : ℤ) = v.1 := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have h₂ : y.val.2 * (g : ℤ) = v.2 := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have e₁ : (d*y.val.1-b*y.val.2) * g = (p : ℤ)*x.val.1 := by
    rw [sub_mul, mul_assoc, mul_assoc b, h₁, h₂, ← det]
    simp only [v, transform]
    ring
  have e₂ : (-c*y.val.1+a*y.val.2) * g = (p : ℤ)*x.val.2 := by
    rw [add_mul, mul_assoc, mul_assoc a, h₁, h₂, ← det]
    simp only [v, transform]
    ring
  have div : g ∣ p := by
    obtain ⟨u,w,hw⟩ := x.property
    apply Int.natCast_dvd_natCast.mp
    refine ⟨u*(d*y.val.1-b*y.val.2)+w*(-c*y.val.1+a*y.val.2), ?_⟩
    linear_combination -u * e₁ - w * e₂ - (p : ℤ) * hw
  have hv : transform (a : ZMod 2) b c d (vec x) = (g : ZMod 2) • vec y := by
    ext
    · simpa [v, transform, vec, mul_comm] using (congrArg (Int.cast : ℤ → ZMod 2) h₁).symm
    · simpa [v, transform, vec, mul_comm] using (congrArg (Int.cast : ℤ → ZMod 2) h₂).symm
  unfold effect
  rw [hv]
  change transform _ _ _ _ (vec y) = _
  rcases (Nat.dvd_prime hp).mp div with hg | hg
  · simp only [hg, Nat.cast_one, one_smul]
    have ep : (p : ZMod 2) = if p = 2 then 0 else 1 := by
      split
      · subst p
        rfl
      · have hn : (p : ZMod 2) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_prime hp]
          omega
        exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hn
    rw [hg, Nat.cast_one, mul_one] at e₁ e₂
    have r : transform (d : ZMod 2) (-↑b) (-↑c) a (vec y) = (p : ZMod 2) • vec x := by
      ext
      · simpa [transform, vec, sub_eq_add_neg] using congrArg (Int.cast : ℤ → ZMod 2) e₁
      · simpa [transform, vec] using congrArg (Int.cast : ℤ → ZMod 2) e₂
    rw [r, ep]
    by_cases htwo : p = 2 <;> simp [htwo, nz y]
  · rw [hg] at e₁ e₂ ⊢
    have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [mul_comm (p : ℤ)] at e₁ e₂
    have r : ¬ (p = 2 ∧ (p : ZMod 2) • vec y ≠ 0) := by
      rintro ⟨rfl, ne⟩
      exact ne (by rw [ZMod.natCast_self, zero_smul])
    rw [if_neg r]
    ext
    · simpa [transform, vec, sub_eq_add_neg] using congrArg (Int.cast : ℤ → ZMod 2) (mul_right_cancel₀ hn e₁)
    · simpa [transform, vec] using congrArg (Int.cast : ℤ → ZMod 2) (mul_right_cancel₀ hn e₂)

lemma term (p : ℕ) (hp : p.Prime) (a b c d : ℤ)
    (det : a*d-b*c = p) (h : a*d-b*c ≠ 0) (x y : CuspRep) :
    heckeTerm a b c d h symb x y =
      effect p a b c d (vec x) - effect p a b c d (vec y) := by
  rw [← adj p hp a b c d det h x, ← adj p hp a b c d det h y]
  ext <;> simp [heckeTerm, symb, transform] <;> ring

lemma eigen (p : ℕ) (hp : p.Prime) (x y : CuspRep) :
    heckePrime p hp symb x y = (if p = 2 then (1 : ZMod 2) else 0) • symb x y := by
  unfold heckePrime
  rw [term p hp _ _ _ _ (by simp)]
  simp_rw [term p hp 1 _ 0 p (by simp)]
  by_cases h : p = 2
  · subst p
    rw [Fin.sum_univ_two, if_pos rfl, one_smul]
    have aux : ∀ u v : V,
        effect 2 2 0 0 1 u - effect 2 2 0 0 1 v +
        (effect 2 1 0 0 2 u - effect 2 1 0 0 2 v +
        (effect 2 1 1 0 2 u - effect 2 1 1 0 2 v)) = u - v := by decide
    exact aux (vec x) (vec y)
  · have ep : (p : ZMod 2) = 1 := by
      have hn : (p : ZMod 2) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_prime hp]
        omega
      exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hn
    simp [effect, h, Finset.sum_const]
    ext <;> simp [ep] <;> ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]

end OMA.Aux_mo_325090

open OMA.S_mo_325090 OMA.Aux_mo_325090

theorem OMA.solution : type_of% @OMA.S_mo_325090.main := by
  let x : CuspRep := ⟨(1,0), ⟨1,0,by norm_num⟩⟩
  let y : CuspRep := ⟨(0,1), ⟨0,1,by norm_num⟩⟩
  have hx : (symb x y).1 = 1 := by simp [symb, vec, x, y]
  refine ⟨symb, symbol, ⟨x,y, ?_⟩, eigen, ?_⟩
  · intro e
    rw [e] at hx
    exact zero_ne_one hx
  intro R _ _ _ K _ base red F hF lift
  have e := hF.equivariant (-1) 0 0 (-1) (by decide) x y
  rw [hF.respectsCusp _ x _ y (by simp [sameCusp, transformCusp, transform, mul_comm])
    (by simp [sameCusp, transformCusp, transform, mul_comm])] at e
  have t : (F x y).1 = -(F x y).1 := by
    simpa [transform] using congrArg Prod.fst e
  have z : (F x y).1 = 0 := by
    apply (mul_eq_zero.mp (show (2 : R) * (F x y).1 = 0 by
      rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp t.symm )).resolve_left (by norm_num)
  have k := congrArg Prod.fst (lift x y)
  simp [z, hx] at k
