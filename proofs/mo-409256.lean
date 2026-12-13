import OMAStatements.S_mo_409256
import Mathlib

-- Problem: mo-409256
-- Upstream: https://mathoverflow.net/questions/409256
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_409256
namespace OMA.Aux_mo_409256
variable {R : Type} [CommRing R] (f g h : ℕ → R) (c : R)

lemma sums (n : ℕ) : sumNat n f = ∑ k ∈ Finset.range n, f k := by
  induction n <;> simp_all [sumNat, Finset.sum_range_succ]

lemma pw (n : ℕ) : powNat c n = c ^ n := by
  induction n <;> simp_all [powNat, pow_succ]

open PowerSeries in
lemma inj : Function.Injective (mk (R := R)) := by
  intro a b e
  funext k
  simpa using congrArg (coeff k) e

open PowerSeries in
lemma mm : mk (polyMul f g) = mk f * mk g := by
  ext k
  simp only [coeff_mul, coeff_mk, polyMul, sums]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) k).symm

lemma comm : polyMul f g = polyMul g f := by
  apply inj
  rw [mm, mm, mul_comm]

lemma assoc : polyMul (polyMul f g) h = polyMul f (polyMul g h) := by
  apply inj
  simp only [mm, mul_assoc]

lemma one : polyMul polyOne f = f := by
  apply inj
  have e : PowerSeries.mk (polyOne : ℕ → R) = 1 := by
    ext k
    simp [PowerSeries.coeff_one, polyOne]
  rw [mm, e, one_mul]

lemma right : polyMul f polyOne = f := by rw [comm, one]

lemma dil1 : polyDilate c polyOne = polyOne := by
  funext k
  by_cases hk : k = 0 <;> simp [polyDilate, polyOne, hk, pw]

lemma dil : polyDilate c (polyMul f g) = polyMul (polyDilate c f) (polyDilate c g) := by
  funext k
  simp only [polyDilate, polyMul, sums, pw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have e : c ^ j * c ^ (k-j) = c ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [← e]
  ring

lemma app (l r : List R) :
    drinfeldProd (l ++ r) = polyMul (drinfeldProd l) (drinfeldProd r) := by
  induction l <;> simp_all [drinfeldProd, one, assoc]

lemma sm (a b : R) :
    polyMul (polySmul a f) (polySmul b g) = polySmul (a*b) (polyMul f g) := by
  funext k
  simp only [polyMul, polySmul, sums, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

variable {q t : R} (hq : q*t = 1)
include hq in
lemma za (i j : ℤ) : zpowR q t i * zpowR q t j = zpowR q t (i+j) := by
  let u : Rˣ := ⟨q,t,hq, (mul_comm t q).trans hq⟩
  have e (k : ℤ) : zpowR q t k = ↑(u ^ k) := by
    cases k with
    | ofNat n =>
      rw [zpowR, pw, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    | negSucc n =>
      rw [zpowR, pw, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      rfl
  rw [e, e, e, zpow_add, Units.val_mul]

lemma lin (a x : R) : polyLinearAB a (a*x) = polySmul a (polyLinear x) := by
  funext k
  unfold polyLinearAB polySmul polyLinear
  split_ifs <;> ring

include hq in
lemma shift (l : List R) :
    polyDilate q (drinfeldProd l) =
      polySmul (q ^ l.length) (drinfeldProd (l.map (fun x => t*x))) := by
  induction l with
  | nil => simp [drinfeldProd, dil1, polySmul, funext_iff]
  | cons x l ih =>
    have e : polyDilate q (polyLinear x) = polySmul q (polyLinear (t*x)) := by
      funext k
      by_cases h : k = 0
      · simp [h, polyDilate, polyLinear, polySmul, pw, ← mul_assoc, hq]
      by_cases h' : k = 1 <;> simp [h,h',polyDilate, polyLinear, polySmul, pw]
    simp only [drinfeldProd, dil, ih, e, sm, List.map_cons, List.length_cons, pow_succ']

include hq in
lemma roots (a : R) (b : ℤ) (m : ℕ) :
    qString q t (a * zpowR q t b) m =
    (List.range m).map (fun k : ℕ => a * zpowR q t (b - 2*k)) := by
  unfold qString
  congr 1
  funext k
  rw [mul_assoc, za hq]
  simp [sub_eq_add_neg]

include hq in
lemma eqn (a : R) (x y b : ℤ) (m : ℕ) (hm : (m : ℤ) = x-y) :
    let l := qString q t (a * zpowR q t (2*x-b-1)) m
    polyMul (polyLinearAB (zpowR q t (b-y)) (a*zpowR q t y))
      (polySmul (powNat q m) (polyDilate t (drinfeldProd l))) =
    polyMul (polyLinearAB (zpowR q t (b-x)) (a*zpowR q t x))
      (polyDilate q (drinfeldProd l)) := by
  intro l
  let F := fun k : ℕ => a * zpowR q t (2*x-b-2*k)
  have ln (v : ℤ) : polyLinearAB (zpowR q t (b-v)) (a*zpowR q t v) =
      polySmul (zpowR q t (b-v)) (polyLinear (a*zpowR q t (2*v-b))) := by
    rw [← lin, mul_left_comm, za hq, show b-v+(2*v-b) = v by omega]
  have len : l.length = m := by simp [l, qString]
  have e (i : ℤ) : l.map (fun z => zpowR q t i * z) =
      (List.range m).map (fun k : ℕ => a*zpowR q t (i+(2*x-b-1-2*k))) := by
    unfold l
    rw [roots hq, List.map_map]
    congr 1
    funext k
    simp only [Function.comp_apply, mul_left_comm (zpowR q t i) a, za hq]
  have L : l.map (fun z => q*z) = (List.range m).map F := by
    have H := e 1
    rw [show zpowR q t 1 = q by change 1*q = q; simp] at H
    rw [H]
    congr 1
    funext k
    unfold F
    rw [show 1+(2*x-b-1-2*(k : ℤ)) = 2*x-b-2*k by omega]
  have T : l.map (fun z => t*z) = (List.range m).map (F ∘ Nat.succ) := by
    have H := e (-1)
    rw [show zpowR q t (-1) = t by change 1*t = t; simp] at H
    rw [H]
    congr 1
    funext k
    simp only [Function.comp_apply, F, Nat.cast_succ]
    rw [show -1+(2*x-b-1-2*(k : ℤ)) = 2*x-b-2*(k+1) by omega]
  have cancel (p : ℕ → R) : polySmul (powNat q m) (polySmul (t^m) p) = p := by
    funext k
    simp [polySmul, pw, ← mul_assoc, ← mul_pow, hq]
  have scale : zpowR q t (b-x) * q^m = zpowR q t (b-y) := by
    have H : q^m = zpowR q t (Int.ofNat m) := (pw q m).symm
    rw [H, za hq, Int.ofNat_eq_natCast, hm, show b-x+(x-y) = b-y by omega]
  have A : polyMul (polyLinear (F m)) (drinfeldProd ((List.range m).map F)) =
      drinfeldProd ((List.range (m+1)).map F) := by
    rw [List.range_succ, List.map_append, app, comm]
    simp [drinfeldProd, right]
  have B : polyMul (polyLinear (F 0)) (drinfeldProd ((List.range m).map (F ∘ Nat.succ))) =
      drinfeldProd ((List.range (m+1)).map F) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, drinfeldProd]
  have S (r : R) (p s : ℕ → R) : polyMul (polySmul r p) s = polySmul r (polyMul p s) := by
    simpa [show polySmul 1 s = s by funext k; simp [polySmul]] using sm p s r 1
  rw [shift ((mul_comm t q).trans hq), shift hq, len, cancel, L, T, ln, ln, S, sm, scale]
  rw [show a*zpowR q t (2*y-b) = F m by unfold F; rw [hm]; ring_nf,
      show a*zpowR q t (2*x-b) = F 0 by simp [F], A, B]

lemma lc (x : R) (k : ℕ) :
    polyMul (polyLinear x) f (k+1) = f k - x*f (k+1) := by
  rw [polyMul, sums, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [polyLinear, sub_eq_add_neg]

lemma lz (x : R) : polyMul (polyLinear x) f 0 = -x*f 0 := by
  simp [polyMul, sumNat, polyLinear]

lemma ev (x u : R) (d : ℕ) :
    polyEval (polyMul (polyLinear x) f) (d+1) u =
      (u-x)*polyEval f d u - x*f (d+1)*powNat u (d+1) := by
  unfold polyEval
  induction d with
  | zero => simp [sumNat, lc, lz, powNat]; ring
  | succ d ih =>
    rw [sumNat, ih, lc, sumNat.eq_2 (fun k => f k * powNat u k) (d+1), powNat.eq_2 u (d+1)]
    ring

lemma facts (F : ℕ → R) (m : ℕ) :
    let p := drinfeldProd ((List.range m).map F)
    p m = 1 ∧ (∀ d, m < d → p d = 0) ∧
    (∀ u, polyEval p m u = prodNat m (fun k => u-F k)) ∧
    (1 ≤ m → p (m-1) = -sumNat m F) := by
  induction m with
  | zero =>
    simp [drinfeldProd, polyOne, polyEval, sumNat, powNat, prodNat]
    intros
    omega
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, app, comm]
    simp only [List.map_cons, List.map_nil, drinfeldProd, right]
    obtain ⟨top, high, eval, trace⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lc, top, high _ (by omega), mul_zero, sub_zero]
    · rintro (_|d) hd
      · omega
      rw [lc, high d (by omega), high (d+1) (by omega), mul_zero, sub_zero]
    · intro u
      rw [ev, high _ (by omega), eval, prodNat]
      ring
    · intro _
      cases m with
      | zero => simp [lz, drinfeldProd, polyOne, sumNat]
      | succ m =>
        rw [Nat.add_sub_cancel, lc, top, sumNat]
        have e := trace (by omega)
        rw [Nat.add_sub_cancel] at e
        rw [e]
        ring

lemma off (q t a : R) (n : ℕ) (i j : Fin n) (m : ℕ) (b : Fin n → ℤ) (ne : j ≠ i) :
    krDrinfeldPoly q t a n i m b j = polyOne := by
  have E : dynkinLabel n (krPartition n i m) j = 0 := by
    unfold dynkinLabel krPartition
    dsimp only
    split_ifs <;> omega
  simp [krDrinfeldPoly, evalDrinfeldPoly, evalDrinfeldRoots, E, qString, drinfeldProd]

lemma single {n : ℕ} (j : Fin n) (F : Fin n → ℕ → R)
    (H : ∀ i, i ≠ j → F i = polyOne) (l : List (Fin n)) (nd : l.Nodup) :
    polyListProd (l.map F) = if j ∈ l then F j else polyOne := by
  induction l with
  | nil => simp [polyListProd]
  | cons i l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, polyListProd, ih hl]
    by_cases h : i = j
    · subst i
      simp [hn, right]
    · simp [H i h, one, Ne.symm h]

end OMA.Aux_mo_409256
open OMA.Aux_mo_409256

theorem OMA.solution : type_of% @OMA.S_mo_409256.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ f g h c l r
    refine ⟨comm f g, assoc f g h, one f, ?_, ?_, dil1 c, dil f g c, app l r⟩
    · funext k
      simp [polyMul, sums, polyZero]
    · funext k
      simp [polyMul, sums, polyAdd, mul_add, Finset.sum_add_distrib]
  · intro R _ q t a hq n lam hd b i
    constructor
    · exact eqn hq a _ _ (b i) (dynkinLabel n lam i) (Int.toNat_of_nonneg (sub_nonneg.mpr (hd i)))
    · intro x hx
      rw [evalDrinfeldRoots, roots hq, List.mem_map] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact ⟨_, rfl⟩
  · intro R _ q t a hq
    refine ⟨?_, ?_, ?_⟩
    · intro d
      rw [evalDrinfeldRoots, roots hq]
      simp [dynkinLabel, two_mul]
    · intro n i j m b
      refine ⟨off q t a n i j m b, ?_⟩
      intro hb
      rw [evalDrinfeldRoots, roots hq]
      simp [dynkinLabel, krPartition, hb, two_mul]
    · intro n lam hd b j
      unfold krFactorProduct
      rw [single j _ (fun i hi => off q t _ n i j _ b (Ne.symm hi)) _ (List.nodup_finRange n),
        if_pos (List.mem_finRange j)]
      have D : dynkinLabel n (krPartition n j (dynkinLabel n lam j)) j = dynkinLabel n lam j := by
        simp [dynkinLabel, krPartition]
        omega
      unfold krDrinfeldPoly evalDrinfeldPoly evalDrinfeldRoots
      rw [D]
      simp only [krPartition, le_refl, if_true, mul_assoc, za hq]
      unfold dynkinLabel
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hd j))]
      ring_nf
  · intro R _ q t a hq n lam b i
    dsimp only
    unfold evalDrinfeldPoly evalDrinfeldRoots
    rw [roots hq]
    exact facts (nakajimaFramingWeight q t a n lam b i) _
