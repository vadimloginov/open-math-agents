import OMAStatements.S_mo_45903
import Mathlib

-- Problem: mo-45903
-- Upstream: https://mathoverflow.net/questions/45903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_45903
open OMA.S_mo_45903

theorem sumFinNat_eq (n : Nat) (f : Fin n → Nat) : sumFinNat n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFinNat, ih, Fin.sum_univ_castSucc]; rfl

theorem sumFinInt_eq (n : Nat) (f : Fin n → Int) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]; rfl

theorem prodFinInt_eq (n : Nat) (f : Fin n → Int) : prodFinInt n f = ∏ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodFinInt, ih, Fin.prod_univ_castSucc]; rfl

theorem intPow_eq (x : Int) (k : Nat) : intPow x k = x ^ k := by
  induction k with
  | zero => rw [intPow, pow_zero]
  | succ k ih => rw [intPow, ih, pow_succ]

theorem skewExp_eq (n : Nat) (a b : Fin n → Nat) :
    skewExp n a b = ∑ i, ∑ j, if j < i then a i * b j else 0 := by
  simp only [skewExp, sumFinNat_eq, Fin.lt_def]

theorem skewExp_add_left (n : Nat) (a b c : Fin n → Nat) :
    skewExp n (fun i => a i + b i) c = skewExp n a c + skewExp n b c := by
  simp only [skewExp_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem skewExp_add_right (n : Nat) (a b c : Fin n → Nat) :
    skewExp n a (fun i => b i + c i) = skewExp n a b + skewExp n a c := by
  simp only [skewExp_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem skewSign_eq (n : Nat) (a b : Fin n → Nat) :
    skewSign n a b = (-1 : ℤ) ^ (skewExp n a b) := by
  unfold skewSign
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow]
  · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]

theorem skewExp_sym (n : Nat) (e b : Fin n → Nat) :
    skewExp n e b + skewExp n b e + ∑ i, e i * b i = (∑ i, e i) * (∑ j, b j) := by
  rw [Finset.sum_mul_sum, skewExp_eq, skewExp_eq]
  rw [Finset.sum_comm (f := fun i j => if j < i then b i * e j else 0)]
  have hd : ∑ i, e i * b i = ∑ i, ∑ j, if i = j then e i * b j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne, mul_comm]
  · subst h; simp
  · simp [h, not_lt.mpr h.le, h.ne']

theorem zmod2_cast (m : ℕ) : ((m : ZMod 2) = 0 ↔ m % 2 = 0) ∧ ((m : ZMod 2) = 1 ↔ m % 2 = 1) := by
  constructor
  · rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']
  · rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

theorem central_iff (n : Nat) (e : Fin n → Nat) :
    IsCentralMonomial n e ↔ ∀ j : Fin n, (∑ i, (e i : ZMod 2)) = (e j : ZMod 2) := by
  have step1 : ∀ b : Fin n → Nat, skewSign n e b = skewSign n b e ↔
      (∑ i, (e i : ZMod 2)) * (∑ j, (b j : ZMod 2)) = ∑ i, (e i : ZMod 2) * (b i : ZMod 2) := by
    intro b
    have h1 : skewSign n e b = skewSign n b e ↔
        ((skewExp n e b : ℕ) : ZMod 2) = ((skewExp n b e : ℕ) : ZMod 2) := by
      rw [ZMod.natCast_eq_natCast_iff']
      unfold skewSign
      rcases Nat.mod_two_eq_zero_or_one (skewExp n e b) with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one (skewExp n b e) with h' | h' <;> simp [h, h']
    have h2 := congrArg (fun m : ℕ => (m : ZMod 2)) (skewExp_sym n e b)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at h2
    rw [h1, ← h2]
    generalize ((skewExp n e b : ℕ) : ZMod 2) = x
    generalize ((skewExp n b e : ℕ) : ZMod 2) = y
    generalize ∑ i, (e i : ZMod 2) * (b i : ZMod 2) = D
    revert x y D
    decide
  unfold IsCentralMonomial
  simp only [step1]
  constructor
  · intro h j
    have := h (basisExp n j)
    have hb : ∀ i, ((basisExp n j i : ℕ) : ZMod 2) = if i = j then 1 else 0 := by
      intro i; unfold basisExp; split_ifs <;> simp
    simp only [hb, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one, mul_ite, mul_zero]
      at this
    exact this
  · intro h b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i]

theorem monom_euler (n : Nat) (e : Fin n → Nat) (a : Fin n → Int) (j : Fin n) :
    a j * evalDerivMonom n e j a = (e j : ℤ) * evalMonom n e a := by
  unfold evalDerivMonom evalMonom
  split_ifs with h
  · rw [h]; simp
  · simp only [prodFinInt_eq, intPow_eq]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => a i ^ e i) (Finset.mem_univ j)]
    have hrest : ∏ x ∈ Finset.univ.erase j, a x ^ (if x = j then e x - 1 else e x) =
        ∏ x ∈ Finset.univ.erase j, a x ^ e x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [if_neg (Finset.ne_of_mem_erase hx)]
    rw [hrest, if_pos rfl]
    have hp : a j * a j ^ (e j - 1) = a j ^ e j := by
      rw [← pow_succ']
      congr 1
      omega
    rw [Int.ofNat_eq_natCast]
    calc a j * (↑(e j) * (a j ^ (e j - 1) * ∏ x ∈ Finset.univ.erase j, a x ^ e x))
        = ↑(e j) * ((a j * a j ^ (e j - 1)) * ∏ x ∈ Finset.univ.erase j, a x ^ e x) := by ring
      _ = _ := by rw [hp]

theorem euler (n d : Nat) (P : HomPoly n) (a : Fin n → Int) (hP : IsHomogeneous n d P) :
    sumFinInt n (fun i => a i * evalDerivPoly n P i a) = Int.ofNat d * evalPoly n P a := by
  rw [sumFinInt_eq]
  induction P with
  | nil => simp [evalDerivPoly, evalPoly]
  | cons t rest ih =>
    obtain ⟨c, e⟩ := t
    have hd : sumFinNat n e = d := hP (c, e) (List.mem_cons_self ..)
    have ih' := ih (fun t ht => hP t (List.mem_cons_of_mem _ ht))
    simp only [evalDerivPoly, evalPoly, mul_add]
    rw [Finset.sum_add_distrib, ih']
    have : ∑ i, a i * (c * evalDerivMonom n e i a) = c * ((d : ℤ) * evalMonom n e a) := by
      have h2 : ∀ i, a i * (c * evalDerivMonom n e i a) = c * ((e i : ℤ) * evalMonom n e a) := by
        intro i; rw [← monom_euler]; ring
      simp only [h2, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sumFinNat_eq] at hd
      rw [← hd]
      push_cast
      ring
    rw [this, Int.ofNat_eq_natCast]
    ring

end OMA.Aux_mo_45903

open OMA.S_mo_45903 OMA.Aux_mo_45903 in
theorem OMA.solution : type_of% @OMA.S_mo_45903.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro n a b c
    simp only [skewSign_eq, skewExp_add_left, skewExp_add_right, ← pow_add]
    ring_nf
  · intro n e hn
    rw [central_iff]
    have hn0 : (n : ZMod 2) = 0 := (zmod2_cast n).1.mpr hn
    constructor
    · intro h i
      have hs : (∑ i, (e i : ZMod 2)) = 0 := by
        have h1 : (∑ i, (e i : ZMod 2)) = ∑ _i : Fin n, (∑ i, (e i : ZMod 2)) :=
          Finset.sum_congr rfl fun j _ => (h j).symm
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn0,
          zero_mul] at h1
        exact h1
      exact (zmod2_cast (e i)).1.mp ((h i).symm.trans hs)
    · intro h j
      have hz : ∀ i, (e i : ZMod 2) = 0 := fun i => (zmod2_cast (e i)).1.mpr (h i)
      simp [hz]
  · intro n e hn
    rw [central_iff]
    have hn1 : (n : ZMod 2) = 1 := (zmod2_cast n).2.mpr hn
    constructor
    · intro h
      have hval : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hval (∑ i, (e i : ZMod 2)) with hs | hs
      · left; intro i; exact (zmod2_cast (e i)).1.mp ((h i).symm.trans hs)
      · right; intro i; exact (zmod2_cast (e i)).2.mp ((h i).symm.trans hs)
    · rintro (h | h) j
      · have hz : ∀ i, (e i : ZMod 2) = 0 := fun i => (zmod2_cast (e i)).1.mpr (h i)
        simp [hz]
      · have hz : ∀ i, (e i : ZMod 2) = 1 := fun i => (zmod2_cast (e i)).2.mpr (h i)
        simp [hz, hn1]
  · intro n hn
    rw [central_iff]
    intro j
    have hn1 : (n : ZMod 2) = 1 := (zmod2_cast n).2.mpr hn
    simp [allOnesExp, hn1]
  · intro s a2 p q
    simp only [fiberToMat2, fiberMul, mat2Mul, Mat2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro s a2 hs ha2 p q h
    obtain ⟨p0, p1, p2, p3⟩ := p
    obtain ⟨q0, q1, q2, q3⟩ := q
    simp only [fiberToMat2, Mat2.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e0 : p0 = q0 := by linarith
    have e1 : s * p1 = s * q1 := by linarith
    have h2' : a2 * (p2 + s * p3) = a2 * (q2 + s * q3) := by linarith
    have h2'' := mul_left_cancel₀ ha2 h2'
    have e2 : p2 = q2 := by linarith
    have e3 : s * p3 = s * q3 := by linarith
    rw [e0, mul_left_cancel₀ hs e1, e2, mul_left_cancel₀ hs e3]
  · intro a2
    refine ⟨⟨⟨0, 1, 0, 0⟩, ⟨rfl, rfl⟩, by simp⟩, ?_, ?_, ?_⟩
    · rintro ⟨p0, p1, p2, p3⟩ q ⟨h0, h2⟩
      simp only at h0 h2
      subst h0 h2
      simp only [InNilpIdeal, fiberMul]
      constructor <;> ring
    · rintro p ⟨q0, q1, q2, q3⟩ ⟨h0, h2⟩
      simp only at h0 h2
      subst h0 h2
      simp only [InNilpIdeal, fiberMul]
      constructor <;> ring
    · rintro ⟨p0, p1, p2, p3⟩ ⟨q0, q1, q2, q3⟩ ⟨h0, h2⟩ ⟨h0', h2'⟩
      simp only at h0 h2 h0' h2'
      subst h0 h2 h0' h2'
      simp only [fiberMul, FiberQ2.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
  · intro t ht
    refine ⟨fun p q => ?_, fun p q => ?_, ?_⟩
    · simp only [axisChar, fiberMul]; ring
    · simp only [axisChar, fiberMul]; ring
    · simp only [axisChar]
      intro h
      apply ht
      linarith
  · intro n d P a hP
    exact euler n d P a hP
  · intro n d P a hd hP
    have hE := euler n d P a hP
    constructor
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · rw [sumFinInt_eq] at hE
        simp only [h, Finset.sum_const_zero] at hE
        have hd0 : (Int.ofNat d) ≠ 0 := by
          rw [Int.ofNat_eq_natCast]; exact_mod_cast (by omega : d ≠ 0)
        exact (mul_eq_zero.mp hE.symm).resolve_left hd0
      · exact (mul_eq_zero.mp (h i)).resolve_left hi
    · rintro ⟨_, h⟩ i
      by_cases hi : a i = 0
      · rw [hi, zero_mul]
      · rw [h i hi, mul_zero]
  · refine ⟨?_, ?_⟩
    · intro t ht
      simp only [polySum2, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide
    · intro a h i
      have h0 := h ⟨0, by omega⟩
      have h1 := h ⟨1, by omega⟩
      simp [polySum2, evalDerivPoly, evalDerivMonom, basisExp, evalMonom, prodFinInt,
        intPow] at h0 h1
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
  · refine ⟨?_, ![0, 1], by decide, by decide⟩
    intro t ht
    simp only [polyAxis2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    decide
