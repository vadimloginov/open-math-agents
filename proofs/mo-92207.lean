import OMAStatements.S_mo_92207
import Mathlib

-- Problem: mo-92207
-- Upstream: https://mathoverflow.net/questions/92207
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_92207
open Matrix OMA.S_mo_92207
variable {m N : ℕ} {F : Type} [Field F]
abbrev S (m : ℕ) := SpecialLinearGroup (Fin (m+1)) ℤ
abbrev G (m : ℕ) (F : Type) [Field F] := GeneralLinearGroup (Fin (m+1)) F

lemma prod {A B : S m} (a : gamma0Mem m N A) (b : gamma0Mem m N B) :
    gamma0Mem m N (A*B) := by
  intro j hj
  change (N : ℤ) ∣ (A.val * B.val) _ _
  rw [mul_apply]
  apply Finset.dvd_sum
  intro i _
  by_cases h : i = Fin.last m
  · subst i
    exact dvd_mul_of_dvd_right (b j hj) _
  exact dvd_mul_of_dvd_left (a i h) _

lemma inverse {A : S m} (a : gamma0Mem m N A) : gamma0Mem m N A⁻¹ := by
  let l := Fin.last m
  let B := (A⁻¹).val
  have t (j) : (N : ℤ) ∣ (1 : Matrix _ _ ℤ) l j - A.val l l * B l j := by
    have e : A.val * B = 1 := congrArg Subtype.val (mul_inv_cancel A)
    rw [← e, mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ l), add_sub_cancel_right]
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (a i (Finset.mem_erase.mp hi).1) _
  intro j hj
  have x := t l
  have y := t j
  rw [one_apply_eq] at x
  rw [one_apply_ne (Ne.symm hj)] at y
  convert dvd_sub (dvd_mul_of_dvd_left x (B l j)) (dvd_mul_of_dvd_left y (B l l)) using 1 <;> try rfl
  change B l j = _
  ring

lemma cmul (g h : G m F) : contragredientGL m F (g*h) =
    contragredientGL m F g * contragredientGL m F h := by
  apply Units.ext
  exact transpose_mul h.inv g.inv

lemma cd (h : (N : F) ≠ 0) : contragredientGL m F (atkinLehnerDiagGL m N F h) =
    (atkinLehnerDiagGL m N F h)⁻¹ := by
  apply Units.ext
  exact diagonal_transpose _

lemma liftA [CharZero F] (h : (N : F) ≠ 0) (A : S m) (a : gamma0Mem m N A) :
    ∃! B : S m, gamma0Mem m N B ∧ slIntToGL m F B =
      atkinLehnerConj m N F h (slIntToGL m F A) := by
  let l := Fin.last m
  let C := (A⁻¹).val
  let T := atkinLehnerConj m N F h (slIntToGL m F A)
  have ex (i j) : ∃ z : ℤ, (z : F) = T.val i j ∧
      (i = l → j ≠ l → (N : ℤ) ∣ z) := by
    change ∃ z : ℤ, (z : F) = (atkinLehnerDiag m N F *
      (C.map (Int.cast : ℤ → F)).transpose * atkinLehnerDiagInv m N F) i j ∧ _
    rw [atkinLehnerDiagInv, mul_diagonal, atkinLehnerDiag, diagonal_mul, transpose_apply, map_apply]
    by_cases hi : i = l
    · by_cases hj : j = l
      · refine ⟨C j i, ?_, by simp [hj]⟩
        simp only [← show l = Fin.last m from rfl, hi, hj, if_true]
        field_simp
      · exact ⟨N * C j i, by simp [← show l = Fin.last m from rfl, hi, hj], fun _ _ => dvd_mul_right _ _⟩
    · by_cases hj : j = l
      · subst j
        obtain ⟨z,hz⟩ := inverse a i hi
        change C l i = _ at hz
        refine ⟨z, ?_, by simp [hi]⟩
        simp only [← show l = Fin.last m from rfl, hi, if_false, if_true, hz, Int.cast_mul,
          Int.cast_natCast, one_mul]
        field_simp
      exact ⟨C j i, by simp [← show l = Fin.last m from rfl, hi, hj], by simp [hi]⟩
  choose b hb using ex
  let M := Matrix.of b
  have eq : (Int.castRingHom F).mapMatrix M = T.val := Matrix.ext fun i j => (hb i j).1
  have detM : M.det = 1 := by
    apply Int.cast_injective (α := F)
    change (Int.castRingHom F) M.det = _
    rw [RingHom.map_det, eq, Int.cast_one]
    let D := atkinLehnerDiagGL m N F h
    change (D.val * ((Int.castRingHom F).mapMatrix C).transpose * D.inv).det = _
    rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, show C.det = 1 from (A⁻¹).property,
      map_one, mul_one, ← det_mul, D.val_inv, det_one]
  refine ⟨⟨M,detM⟩, ⟨fun j hj => (hb l j).2 rfl hj, Units.ext eq⟩, ?_⟩
  intro B hB
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply Int.cast_injective (α := F)
  exact (congrArg (fun g : G m F => g.val i j) hB.2).trans (hb i j).1.symm

lemma witness (hm : 2 ≤ m) (N : ℕ) :
    ∃ A : S m, gamma0Mem m N A ∧ A.val.trace = (m:ℤ)+1 ∧
      (A⁻¹).val.trace = (m:ℤ)+1-N := by
  let i : Fin (m+1) := ⟨0, by omega⟩
  let j : Fin (m+1) := ⟨1, by omega⟩
  let k := Fin.last m
  have ij : i ≠ j := by simp [i,j]
  have ki : k ≠ i := by simp [k,i,Fin.ext_iff]; omega
  have jk : j ≠ k := by simp [k,j,Fin.ext_iff]; omega
  refine ⟨SpecialLinearGroup.transvection ij 1 * SpecialLinearGroup.transvection ki (N:ℤ) *
    SpecialLinearGroup.transvection jk 1, ?_, ?_, ?_⟩
  · apply prod
    · apply prod
      · intro x hx
        change (N:ℤ) ∣ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) + single i j (1:ℤ)) k x
        simp [ki.symm, show k ≠ x from hx.symm]
      · intro x hx
        change (N:ℤ) ∣ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) + single k i (N:ℤ)) k x
        simp [one_apply_ne (show k ≠ x from hx.symm), single_apply]
        split <;> simp
    · intro x hx
      change (N:ℤ) ∣ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) + single j k (1:ℤ)) k x
      simp [one_apply_ne (show k ≠ x from hx.symm), jk]
  · change trace (((1 : Matrix _ _ ℤ) + single i j 1) * (1 + single k i (N:ℤ)) *
      (1 + single j k 1)) = _
    simp [add_mul, mul_add, single_mul_single_of_ne _ _ _ _ jk,
      single_mul_single_of_ne _ _ _ _ ij, single_mul_single_same,
      trace_single_eq_of_ne _ _ _ ij, trace_single_eq_of_ne _ _ _ ki,
      trace_single_eq_of_ne _ _ _ jk, trace_single_eq_of_ne _ _ _ ki.symm]
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, SpecialLinearGroup.transvection_inv,
      SpecialLinearGroup.transvection_inv, SpecialLinearGroup.transvection_inv]
    change trace (((1 : Matrix _ _ ℤ) + single j k (-1)) *
      ((1 + single k i (-(N:ℤ))) * (1 + single i j (-1)))) = _
    simp [add_mul, mul_add, single_mul_single_of_ne _ _ _ _ ki, single_mul_single_same,
      trace_single_eq_of_ne _ _ _ ij, trace_single_eq_of_ne _ _ _ ki,
      trace_single_eq_of_ne _ _ _ jk, trace_single_eq_of_ne _ _ _ jk.symm,
      trace_single_eq_of_ne _ _ _ ij.symm, trace_single_eq_same]
    ring

lemma cyclic (W g : G m F) : (W*g*W⁻¹).val.trace = g.val.trace := by
  change trace (W.val * g.val * W.inv) = _
  rw [trace_mul_cycle, W.inv_val, one_mul]

lemma two (g : G 1 F) (e : g.val.det = 1) :
    contragredientGL 1 F g = frickeGL2 1 F (by simp) * g * (frickeGL2 1 F (by simp))⁻¹ := by
  have t : g.inv = g.val.adjugate := by
    rw [← one_mul g.val.adjugate, ← g.inv_val, mul_assoc, mul_adjugate, e, one_smul, mul_one]
  apply Units.ext
  change g.inv.transpose = (frickeGL2 1 F (by simp)).val * g.val * (frickeGL2 1 F (by simp)).inv
  rw [t, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frickeGL2, mul_apply, vecMul, dotProduct, Fin.sum_univ_two]

lemma dj (h : (N : F) ≠ 0) :
    atkinLehnerDiagGL 1 N F h * frickeGL2 1 F (by simp) = frickeGL2 N F h := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [atkinLehnerDiagGL, atkinLehnerDiag, frickeGL2, diagonal_mul, Fin.last]

lemma cc (g : G m F) : contragredientGL m F (contragredientGL m F g) = g := by
  apply Units.ext
  exact transpose_transpose _

lemma cdi (h : (N : F) ≠ 0) : contragredientGL m F (atkinLehnerDiagGL m N F h)⁻¹ =
    atkinLehnerDiagGL m N F h := by
  apply Units.ext
  exact diagonal_transpose _

lemma orth (k : G m F) (e : k.val.transpose * k.val = 1) : contragredientGL m F k = k := by
  have t := congrArg (fun M => M * k.inv) e
  change k.val.transpose * k.val * k.inv = 1 * k.inv at t
  rw [mul_assoc, k.val_inv, mul_one, one_mul] at t
  apply Units.ext
  change k.inv.transpose = _
  rw [← t, transpose_transpose]

lemma central (c : Fˣ) (g : G m F) : g * scalarGL m F c = scalarGL m F c * g := by
  apply Units.ext
  exact (scalar_commute (c : F) (fun _ => mul_comm _ _) g.val).eq.symm

lemma cs (c : Fˣ) : contragredientGL m F (scalarGL m F c) = scalarGL m F c⁻¹ := by
  apply Units.ext
  exact diagonal_transpose _

end OMA.Aux_mo_92207

open OMA.Aux_mo_92207 OMA.S_mo_92207 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_92207.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m N hn
    refine ⟨?_, fun _ _ => prod, fun _ => inverse, ?_⟩
    · intro j hj
      change (N:ℤ) ∣ (1 : Matrix _ _ ℤ) (Fin.last m) j
      rw [one_apply_ne hj.symm]
      exact dvd_zero _
    intro F _ _ h
    refine ⟨?_, ?_, liftA h⟩
    · intro g k
      simp [atkinLehnerConj, cmul, mul_assoc]
    · intro g
      simp [atkinLehnerConj, cmul, cd, cc, cdi, mul_assoc]
  · intro m N hn F _ _ V _ _ h
    let W := atkinLehnerOp m N F h V
    have invol (f : G m F → V) : W (W f) = f := by
      funext g
      simp [W, atkinLehnerOp, cmul, cd, cc]
    have left (f : G m F → V) (hf : IsLeftGamma0Inv m N F V f) :
        IsLeftGamma0Inv m N F V (W f) := by
      intro A a g
      obtain ⟨B,⟨b,e⟩,_⟩ := liftA h A a
      have t := hf B b (atkinLehnerDiagGL m N F h * contragredientGL m F g)
      rw [e] at t
      simpa [W, atkinLehnerOp, atkinLehnerConj, cmul, mul_assoc] using t
    have right (f : G m F → V) (hf : IsRightOrthInv m F V f) :
        IsRightOrthInv m F V (W f) := by
      intro g k e
      unfold W atkinLehnerOp
      rw [cmul, orth k e, ← mul_assoc, hf _ k e]
    refine ⟨invol, left, right, ?_, ?_⟩
    · intro f χ hf c g
      unfold atkinLehnerOp
      rw [cmul, cs, ← mul_assoc, central, mul_assoc, hf]
    intro f a b
    have l := left f a
    have r := right f b
    let q : ℚ := 1/2
    refine ⟨fun g => q • (f g + W f g), fun g => q • (f g - W f g), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A ha g
      simp only [a A ha, l A ha]
    · intro g k hk
      simp only [b g k hk, r g k hk]
    · intro A ha g
      simp only [a A ha, l A ha]
    · intro g k hk
      simp only [b g k hk, r g k hk]
    · funext g
      change q • (W f g + W (W f) g) = _
      rw [invol, add_comm]
    · funext g
      change q • (W f g - W (W f) g) = -(q • (f g - W f g))
      rw [invol, ← smul_neg, neg_sub]
    · funext g
      simp only [Pi.add_apply, q]
      module
  · intro N hn F _ _ V h
    let J := frickeGL2 1 F (by simp)
    constructor
    · intro g e
      unfold atkinLehnerConj
      rw [two g e, ← dj h, _root_.mul_inv_rev]
      simp only [mul_assoc]
    · intro f hf g e
      have o : J.inv.transpose * J.inv = 1 := by
        have u : J.inv.transpose = J.val := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [J, frickeGL2]
        rw [u, J.val_inv]
      unfold atkinLehnerOp
      rw [two g e, ← mul_assoc, ← mul_assoc, dj h]
      exact hf _ J⁻¹ o
  · intro m N hm hn F _ _ h
    obtain ⟨A,a,b,c⟩ := witness hm N
    have tr (B : S m) : (slIntToGL m F B).val.trace = (B.val.trace : F) :=
      (AddMonoidHom.map_trace (Int.castRingHom F) B.val).symm
    have x : (slIntToGL m F A).val.trace = ((m+1 : ℕ) : F) := by
      rw [tr, b]
      push_cast
      rfl
    have y : (atkinLehnerConj m N F h (slIntToGL m F A)).val.trace =
        ((m+1 : ℕ) : F) - N := by
      unfold atkinLehnerConj
      rw [cyclic]
      change (slIntToGL m F A⁻¹).val.transpose.trace = _
      rw [trace_transpose, tr, c]
      push_cast
      rfl
    have ne : (atkinLehnerConj m N F h (slIntToGL m F A)).val.trace ≠
        (slIntToGL m F A).val.trace := by
      rw [x,y]
      exact fun e => h (sub_eq_self.mp e)
    refine ⟨⟨A,a,x,y,ne⟩, ?_⟩
    rintro ⟨W,hw⟩
    apply ne
    rw [← hw A a, cyclic]
