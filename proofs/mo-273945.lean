import OMAStatements.S_mo_273945
import Mathlib

-- Problem: mo-273945
-- Upstream: https://mathoverflow.net/questions/273945
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_273945
open OMA.S_mo_273945

lemma rangeSum {C : Type} [CommRing C] (p : ℕ) [NeZero p] (F : ℕ → C) :
    sumRange p F = ∑ x : ZMod p, F x.val := by
  have h (n : ℕ) : sumRange n F = ∑ i ∈ Finset.range n, F i := by
    induction n with
    | zero => simp [sumRange]
    | succ n ih => rw [sumRange, ih, Finset.sum_range_succ]
  rw [h]
  symm
  exact Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt)
    (fun x _ y _ e => ZMod.val_injective p e)
    (fun i hi => ⟨i, Finset.mem_univ _, (ZMod.val_natCast p i).trans
      (Nat.mod_eq_of_lt (Finset.mem_range.mp hi))⟩) (fun _ _ => rfl)

lemma flipSum {p : ℕ} [Fact p.Prime] {C : Type} [CommRing C]
    (X : MulChar (ZMod p) C) (Y : AddChar (ZMod p) C) :
    _root_.gaussSum X Y⁻¹ = X (-1) * _root_.gaussSum X Y := by
  unfold _root_.gaussSum
  rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => X x * Y⁻¹ x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change X (-x) * Y⁻¹ (-x) = _
  rw [AddChar.inv_apply, neg_neg, ← neg_one_mul x, map_mul, mul_assoc]

end OMA.Aux_mo_273945

open OMA.S_mo_273945 OMA.Aux_mo_273945 in
theorem OMA.solution : type_of% @OMA.S_mo_273945.main := by
  intro C V _ _ j p k χ z w a l s T r L f hp hj hz hc hf
  let _ : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
  let _ : Fact (1 < p) := ⟨hp.1⟩
  obtain ⟨hone, hdom, hadd, hmul, hj1, _⟩ := hj
  let _ : Nontrivial C := ⟨1, 0, hone⟩
  let _ : NoZeroDivisors C := ⟨fun {x y} => hdom x y⟩
  let _ : IsDomain C := NoZeroDivisors.to_isDomain C
  let J : C →+* C := RingHom.mk' (show C →* C from ⟨⟨j, hj1⟩, hmul⟩) hadd
  obtain ⟨hper, h0, h1, hm, hu, c, cp, cl, cn⟩ := hc
  have per : Function.Periodic χ p := hper
  have zp : Function.Periodic (fun n : ℕ => z ^ n) p := fun n => by
    simp [pow_add, hz.1]
  let X : MulChar (ZMod p) C := {
    toFun := fun x => χ x.val
    map_one' := by simp [ZMod.val_one, h1]
    map_mul' := fun x y => by rw [ZMod.val_mul, per.map_mod_nat, hm]
    map_nonunit' := fun x hx => by
      simp only [isUnit_iff_ne_zero, not_ne_iff] at hx
      subst x
      simpa using h0 }
  let Y : AddChar (ZMod p) C := {
    toFun := fun x => z ^ x.val
    map_zero_eq_one' := by simp
    map_add_eq_mul' := fun x y => by
      rw [ZMod.val_add, zp.map_mod_nat, pow_add] }
  have xn : X ≠ 1 := by
    intro e
    have v : (c : ZMod p).val = c := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt cl]
    have ne : (c : ZMod p) ≠ 0 := by
      intro he
      rw [he, ZMod.val_zero] at v
      omega
    apply cn
    calc
      χ c = X c := congrArg χ v.symm
      _ = 1 := by rw [e, MulChar.one_apply (isUnit_iff_ne_zero.mpr ne)]
  have yp : Y.IsPrimitive := by
    apply AddChar.IsPrimitive.of_ne_one
    intro e
    apply hz.2.2 1 le_rfl hp.1
    calc
      z ^ 1 = Y 1 := congrArg (fun n : ℕ => z ^ n) (ZMod.val_one p).symm
      _ = 1 := by rw [e, AddChar.one_apply]
  have xi (x : ZMod p) : J (X x) = X⁻¹ x := by
    rw [MulChar.inv_apply']
    by_cases h : x = 0
    · have x0 : X 0 = 0 := by change χ (ZMod.val (0 : ZMod p)) = 0; rw [ZMod.val_zero, h0]
      rw [h, inv_zero, x0, map_zero]
    apply left_inv_eq_right_inv (a := X x)
    · rw [mul_comm]
      exact hu x.val (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp h)) x.val_lt
    rw [← map_mul, mul_inv_cancel₀ h, map_one]
  have yi (x : ZMod p) : J (Y x) = Y⁻¹ x := by
    apply left_inv_eq_right_inv (a := Y x)
    · rw [mul_comm]
      change z ^ x.val * J (z ^ x.val) = 1
      rw [map_pow, ← mul_pow]
      exact (congrArg (fun t : C => t ^ x.val) hz.2.1).trans (one_pow _)
    rw [AddChar.inv_apply, ← Y.map_add_eq_mul, add_neg_cancel, Y.map_zero_eq_one]
  have gx : OMA.S_mo_273945.gaussSum p χ z = _root_.gaussSum X Y :=
    rangeSum p _
  have gj : j (OMA.S_mo_273945.gaussSum p χ z) = _root_.gaussSum X⁻¹ Y⁻¹ := by
    rw [gx]
    change J (_root_.gaussSum X Y) = _
    simp only [_root_.gaussSum, map_sum, map_mul, xi, yi]
  have gc : OMA.S_mo_273945.gaussSum p (fun n => j (χ n)) z = _root_.gaussSum X⁻¹ Y := by
    unfold OMA.S_mo_273945.gaussSum
    rw [rangeSum]
    exact Finset.sum_congr rfl fun x _ => congrArg (· * Y x) (xi x)
  have ex : X (-1) = χ (p - 1) := by
    change χ (ZMod.val (-1 : ZMod p)) = _
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
  have sq : χ (p - 1) * χ (p - 1) = 1 := by
    rw [← ex, ← map_mul, neg_mul_neg, one_mul, map_one]
  have je : j (χ (p - 1)) = χ (p - 1) := by
    rw [← ex]
    exact (xi (-1)).trans (by rw [MulChar.inv_apply', inv_neg, inv_one])
  have gg := gaussSum_mul_gaussSum_eq_card xn yp
  rw [ZMod.card] at gg
  refine ⟨by rw [gj, gx, gg], ?_, ?_⟩
  · rw [gx, gc, ← gg, flipSum, MulChar.inv_apply', inv_neg, inv_one, ex]
    linear_combination -(_root_.gaussSum X Y * _root_.gaussSum X⁻¹ Y) * sq
  obtain ⟨_, hw, jw, _, ta, ts, tt, tw, rs, rr, rt, la, ls, gamma, lf, lr,
    hecke, fr, van, shift⟩ := hf
  let W := frickeMat p
  have ll : l * j l = 1 := by
    have h := rt f
    rw [fr, rs, rr] at h
    have h' := congrArg L h
    rw [ls, lf, mul_one, ls] at h'
    have h'' := tt f W W
    unfold W at h''
    rw [tw, fr, ts] at h''
    have q := congrArg L h''
    rw [ls, ls, lf, mul_one] at q
    rw [h', mul_left_comm, q, sq]
  refine ⟨ll, ?_⟩
  let B := fun b : ℕ => T f (1, (b : ℤ), 0, (p : ℤ))
  let D := fun v : V => L (T v W)
  have da (v u : V) : D (v + u) = D v + D u := by simp only [D, ta, la]
  have ds (n : ℕ) : D (sumRangeV n B) = sumRange n (fun b => D (B b)) := by
    induction n with
    | zero =>
      have q := da 0 0
      rw [zero_add] at q
      exact (add_eq_left.mp q.symm)
    | succ n ih => rw [sumRangeV, da, ih, sumRange]
  have term (x : ZMod p) : D (B x.val) = X x⁻¹ * Y⁻¹ x⁻¹ := by
    by_cases h : x = 0
    · subst x
      have m : matMul (1, 0, 0, p) W = matMul W (p, 0, 0, 1) := by
        simp [matMul, W, frickeMat]
      have x0 : X 0 = 0 := by
        change χ (ZMod.val (0 : ZMod p)) = 0
        rw [ZMod.val_zero, h0]
      simp only [D, B, ZMod.val_zero, Nat.cast_zero, tt, m, inv_zero, x0, zero_mul]
      rw [← tt]
      exact van
    let u := x⁻¹.val
    have ul : u < p := ZMod.val_lt _
    have up : 0 < u := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp (inv_ne_zero h))
    have dv : (p : ℤ) ∣ (x.val : ℤ) * u - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [u, mul_inv_cancel₀ h]
    obtain ⟨b, hb⟩ := dv
    have det : (x.val : ℤ) * u - b * p = 1 := by linear_combination hb
    have m : matMul (1, x.val, 0, p) W =
        matMul (x.val, b, p, u) (p, -(u : ℤ), 0, p) := by
      simp only [matMul, W, frickeMat]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp
      · ring
      · linear_combination det
      · ring
      · ring
    have um : ((u : ℤ) % (p : ℤ)).toNat = u := by
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    unfold D B
    rw [tt, m, ← tt, gamma _ _ _ _ det (dvd_refl _), ts, ls, shift, um, lf,
      mul_one, Nat.mod_eq_of_lt (show p - u < p by omega), AddChar.inv_apply]
    let _ : NeZero x⁻¹ := ⟨inv_ne_zero h⟩
    change χ u * z ^ (p - u) = χ u * z ^ (ZMod.val (-x⁻¹))
    rw [ZMod.val_neg_of_ne_zero]
  have phase : a * l = w * χ (p - 1) * OMA.S_mo_273945.gaussSum p χ z := by
    have q := congrArg D hecke.symm
    change L (T (s a f) W) = L (T (s w (sumRangeV p B)) W) at q
    rw [ts, ts, ls, ls, show T f W = s l (r f) from fr, ls, lr, mul_one] at q
    change a * l = w * D (sumRangeV p B) at q
    rw [q, ds, rangeSum, gx, mul_assoc, ← ex, ← flipSum]
    exact congrArg (w * ·) ((Finset.sum_congr rfl fun x _ => term x).trans
      (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => X x * Y⁻¹ x)))
  refine ⟨phase, ?_, ?_⟩
  · calc
      a = a * l * j l := by rw [mul_assoc, ll, mul_one]
      _ = _ := by rw [phase]; ring
  · have q := congrArg j phase
    simp only [hmul, jw, je, gj] at q
    rw [gx] at phase
    calc
      a * j a = a * l * (j a * j l) := by
        rw [mul_mul_mul_comm, ll, mul_one]
      _ = _ := by
        rw [phase, q, mul_mul_mul_comm (w * χ (p - 1)), gg,
          mul_mul_mul_comm w, sq, mul_one, hw]
