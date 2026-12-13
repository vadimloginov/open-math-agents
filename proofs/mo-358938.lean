import OMAStatements.S_mo_358938
import Mathlib

-- Problem: mo-358938
-- Upstream: https://mathoverflow.net/questions/358938
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_358938
open OMA.S_mo_358938 Finset

lemma sums {G : Type} [AddCommGroup G] (m : ℕ) (f : ℕ → G) :
    sumNat m f = ∑ i ∈ range m, f i := by
  induction m <;> simp [sumNat, sum_range_succ, *]

variable {A : Type} [Ring A]

lemma app (l t : List (A × A)) : commSum (l ++ t) = commSum l + commSum t := by
  induction l with
  | nil => simp [commSum]
  | cons a l ih => cases a; simp [commSum, ih, add_assoc]

lemma negs (l : List (A × A)) : commSum (l.map Prod.swap) = -commSum l := by
  induction l with
  | nil => simp [commSum]
  | cons a l ih => cases a; simp [commSum, ih]; abel

lemma relsum (m : ℕ) (f g : ℕ → A) (h : ∀ i, HH0Rel A (f i) (g i)) :
    HH0Rel A (∑ i ∈ range m, f i) (∑ i ∈ range m, g i) := by
  induction m with
  | zero => exact ⟨[], by simp [commSum]⟩
  | succ m ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨t, ht⟩ := h m
    exact ⟨l ++ t, by rw [app, ← hl, ← ht, sum_range_succ, sum_range_succ]; abel⟩

lemma cyc (a b : A) : HH0Rel A (a*b) (b*a) :=
  ⟨[(a,b)], by simp [commSum]⟩

def plus : HH0 A → HH0 A → HH0 A :=
  Quot.lift₂ (fun a b => hh0Mk (a+b))
    (by rintro a b c ⟨l,h⟩; exact Quot.sound ⟨l, by rw [← h]; abel⟩)
    (by rintro a b c ⟨l,h⟩; exact Quot.sound ⟨l, by rw [← h]; abel⟩)

def minus : HH0 A → HH0 A :=
  Quot.lift (fun a => hh0Mk (-a))
    (by rintro a b ⟨l,h⟩; exact Quot.sound ⟨l.map Prod.swap, by rw [negs, ← h]; abel⟩)

lemma part0 :
(∀ (A : Type) [Ring A],
      ∃ (hhAdd : HH0 A → HH0 A → HH0 A) (hhZero : HH0 A) (hhNeg : HH0 A → HH0 A),
        (∀ x y z, hhAdd (hhAdd x y) z = hhAdd x (hhAdd y z)) ∧
        (∀ x y, hhAdd x y = hhAdd y x) ∧
        (∀ x, hhAdd hhZero x = x ∧ hhAdd (hhNeg x) x = hhZero) ∧
        (∀ a b : A, hh0Mk (a * b) = hh0Mk (b * a)) ∧
        (∀ (G : Type) [AddCommGroup G] (τ : A → G),
          (∀ x y, τ (x + y) = τ x + τ y) →
          (∀ x y, τ (x * y) = τ (y * x)) →
          ∃ τBar : HH0 A → G,
            (∀ a, τBar (hh0Mk a) = τ a) ∧
            (∀ ψ : HH0 A → G, (∀ a, ψ (hh0Mk a) = τ a) → ∀ q, ψ q = τBar q)) ∧
        (∀ (r s : Nat) (U V : Nat → Nat → A),
          eulerClassMat r (matMul s U V) = eulerClassMat s (matMul r V U)) ∧
        (∀ (r s : Nat) (P Q : Nat → Nat → A),
          eulerClassMat (r + s) (matBlockDiag r P Q) =
            hhAdd (eulerClassMat r P) (eulerClassMat s Q))) := by
  intro A inst
  refine ⟨plus, hh0Mk 0, minus, ?_, ?_, ?_, fun a b => Quot.sound (cyc a b), ?_, ?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg hh0Mk (add_assoc a b c)
  · rintro ⟨a⟩ ⟨b⟩
    exact congrArg hh0Mk (add_comm a b)
  · rintro ⟨a⟩
    exact ⟨congrArg hh0Mk (zero_add a), congrArg hh0Mk (neg_add_cancel a)⟩
  · intro G ig τ ha ht
    let T : A →+ G := AddMonoidHom.mk' τ ha
    have hz (l : List (A × A)) : T (commSum l) = 0 := by
      induction l with
      | nil => exact map_zero T
      | cons a l ih =>
        obtain ⟨x,y⟩ := a
        rw [commSum, map_add, map_sub, ih, show T (x*y) = T (y*x) from ht x y]
        simp
    have well : ∀ a b, HH0Rel A a b → T a = T b := by
      rintro a b ⟨l,h⟩
      rw [← sub_eq_zero, ← map_sub, h, hz]
    refine ⟨Quot.lift T well, fun _ => rfl, ?_⟩
    rintro ψ h ⟨a⟩
    exact h a
  · intro r s U V
    simp only [eulerClassMat, matMul, sums]
    rw [sum_comm (s := range s)]
    apply Quot.sound
    apply relsum
    intro i
    apply relsum
    intro j
    exact cyc _ _
  · intro r s P Q
    unfold eulerClassMat
    change hh0Mk _ = hh0Mk (_ + _ : A)
    simp only [sums, sum_range_add]
    apply congrArg hh0Mk
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [matBlockDiag, mem_range.mp hi]
    · apply sum_congr rfl
      intro i _
      simp [matBlockDiag]

variable {R : Type} [CommRing R] {n : ℕ}
open PowerSeries

noncomputable def cut (n : ℕ) (f : PowerSeries R) : TruncPoly R n := fun p => coeff p.val f

lemma onto (a : TruncPoly R n) : ∃ f : PowerSeries R, a = cut n f := by
  refine ⟨PowerSeries.mk (fun i => if h : i < n+1 then a ⟨i,h⟩ else 0), ?_⟩
  funext p
  simp only [cut, coeff_mk, dif_pos p.isLt]

lemma prodcut (f g : PowerSeries R) :
    truncMul (cut n f) (cut n g) = cut n (f*g) := by
  funext p
  simp only [truncMul, cut, sums, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  apply sum_congr rfl
  intro i hi
  rw [dif_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma unitcut : (truncOne : TruncPoly R n) = cut n 1 := by
  funext p
  simp [cut, truncOne, coeff_one]

lemma hp (m : ℕ) :
    (truncPow hClass m : TruncPoly R n) = cut n (X ^ m) := by
  have hx : (hClass : TruncPoly R n) = cut n X := by
    funext p
    simp [hClass, cut, coeff_X]
  induction m with
  | zero => rw [truncPow, pow_zero, unitcut]
  | succ m ih => rw [truncPow, ih, hx, prodcut, pow_succ]

lemma sign (m : ℕ) (x : R) :
    (if m % 2 = 0 then x else -x) = (-1 : R)^m * x := by
  by_cases h : m % 2 = 0
  · simp [h, (Nat.even_iff.mpr h).neg_pow]
  · have ho : Odd m := Nat.odd_iff.mpr (by omega)
    simp [h, ho.neg_pow]

lemma part1 :
(∀ (R : Type) [CommRing R] (n : Nat),
      (∀ a b c : TruncPoly R n, truncMul (truncMul a b) c = truncMul a (truncMul b c)) ∧
      (∀ a b : TruncPoly R n, truncMul a b = truncMul b a) ∧
      (∀ a : TruncPoly R n, truncMul truncOne a = a) ∧
      (∀ a b c : TruncPoly R n, truncMul a (truncAdd b c) = truncAdd (truncMul a b) (truncMul a c)) ∧
      (truncPow (R := R) (n := n) hClass (n + 1) = truncZero) ∧
      (∀ a : TruncPoly R n, mukaiDual (mukaiDual a) = a) ∧
      (∀ a b : TruncPoly R n, mukaiDual (truncMul a b) = truncMul (mukaiDual a) (mukaiDual b))) := by
  intro R inst n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    obtain ⟨f,rfl⟩ := onto a
    obtain ⟨g,rfl⟩ := onto b
    obtain ⟨h,rfl⟩ := onto c
    rw [prodcut, prodcut, prodcut, prodcut, mul_assoc]
  · intro a b
    obtain ⟨f,rfl⟩ := onto a
    obtain ⟨g,rfl⟩ := onto b
    rw [prodcut, prodcut, mul_comm]
  · intro a
    obtain ⟨f,rfl⟩ := onto a
    rw [unitcut, prodcut, one_mul]
  · intro a b c
    funext p
    simp only [truncMul, sums, truncAdd, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp [Nat.le_of_lt_succ (mem_range.mp hi), mul_add]
  · rw [hp]
    funext p
    simp [cut, coeff_X_pow, ne_of_lt p.isLt, truncZero]
  · intro a
    funext p
    unfold mukaiDual
    split <;> simp
  · intro a b
    funext p
    simp only [mukaiDual, sign, truncMul, sums, mul_sum]
    apply sum_congr rfl
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [dif_pos h]
    have e : (-1 : R)^p.val = (-1 : R)^i * (-1 : R)^(p.val-i) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [e]
    ring

lemma cast (m : ℕ) : natCastR R m = (m : R) := by
  induction m <;> simp [natCastR, *]

lemma pw (x : R) (m : ℕ) : powR x m = x^m := by
  induction m <;> simp [powR, pow_succ, *]

lemma fac (m : ℕ) : factNat m = m.factorial := by
  induction m <;> simp [factNat, Nat.factorial_succ, *]

lemma bin (m j : ℕ) : chooseNat m j = m.choose j := by
  induction m generalizing j with
  | zero => cases j <;> simp [chooseNat]
  | succ m ih => cases j <;> simp [chooseNat, Nat.choose, ih]

lemma kos (m d : ℕ) (hd : d < m) (k v : R) :
    ∑ j ∈ range (m+1), (-1 : R)^j * (m.choose j : R) * ((k-j)^d * v) = 0 := by
  have H := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := R) hd) (-k)
  rw [fwdDiff_iter_eq_sum_shift] at H
  change _ = (0 : R) at H
  calc
    _ = (-1 : R)^m * (-1 : R)^d * v *
        ∑ j ∈ range (m+1), ((-1 : ℤ)^(m-j) * m.choose j) • (-k + j • (1:R))^d := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have h := Nat.le_of_lt_succ (mem_range.mp hj)
      have e : (-1 : R)^m * (-1 : R)^(m-j) = (-1 : R)^j := by
        rw [← pow_add, show m+(m-j) = j + 2*(m-j) by omega, pow_add, pow_mul]
        simp
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, nsmul_eq_mul, mul_one]
      rw [← e, show k - (j:R) = -1 * (-k+j) by ring, mul_pow]
      ring
    _ = 0 := by rw [H, mul_zero]

lemma invbin (v : ℕ → R) (hv : ∀ i, i ≤ n → (i.factorial : R) * v i = 1)
    (m i : ℕ) (hm : m ≤ n) (hi : i ≤ m) :
    v i * v (m-i) = (m.choose i : R) * v m := by
  have e := congrArg (fun x : ℕ => (x:R)) (Nat.choose_mul_factorial_mul_factorial hi)
  simp only [Nat.cast_mul] at e
  calc
    _ = ((m.factorial : R) * v m) * (v i * v (m-i)) := by rw [hv m hm, one_mul]
    _ = (m.choose i : R) * v m * ((i.factorial : R) * v i) *
        (((m-i).factorial : R) * v (m-i)) := by rw [← e]; ring
    _ = _ := by rw [hv i (by omega), hv (m-i) (by omega), mul_one, mul_one]

lemma part2 :
(∀ (R : Type) [CommRing R] (n : Nat) (invFact : Nat → R),
      (∀ p, p ≤ n → natCastR R (factNat p) * invFact p = 1) →
      (∀ k ℓ : R, truncMul (chO (n := n) invFact k) (chO (n := n) invFact ℓ) =
        chO (n := n) invFact (k + ℓ)) ∧
      (∀ k : R, mukaiDual (chO (n := n) invFact k) = chO (n := n) invFact (-k)) ∧
      (∀ (k : R) (p : Fin (n + 1)),
        sumNat (n + 2) (fun j =>
          (if j % 2 = 0 then (1 : R) else -1) *
            natCastR R (chooseNat (n + 1) j) *
            chO (n := n) invFact (k - natCastR R j) p) = 0)) := by
  intro R inst n v hv
  simp only [cast, fac] at hv
  refine ⟨?_, ?_, ?_⟩
  · intro k l
    funext p
    simp only [truncMul, sums, chO, pw, add_pow, sum_mul]
    apply sum_congr rfl
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [dif_pos h]
    have e := invbin v hv p.val i (by omega) h
    linear_combination k^i * l^(p.val-i) * e
  · intro k
    funext p
    simp only [mukaiDual, sign, chO, pw, neg_eq_neg_one_mul k, mul_pow]
    ring
  · intro k p
    simp only [sums, sign, mul_one, cast, bin, chO, pw]
    exact kos (n+1) p.val p.isLt k (v p.val)

lemma pairing (v : ℕ → R) (hv : ∀ i, i ≤ 3 → natCastR R (factNat i) * v i = 1)
    (hn : n ≤ 3) (td : TruncPoly R n) (k l : R) :
    mukaiPairing td (chO v k) (chO v l) =
      truncMul (chO v (l-k)) td ⟨n, Nat.lt_succ_self n⟩ := by
  obtain ⟨hm, hd, _⟩ := part2 R n v (fun i hi => hv i (hi.trans hn))
  rw [mukaiPairing, hd, hm, add_comm, ← sub_eq_add_neg]

lemma part3 :
(∀ (R : Type) [CommRing R] (invFact : Nat → R),
      (∀ p, p ≤ 3 → natCastR R (factNat p) * invFact p = 1) →
      ∀ k ℓ : R,
        let td1 : TruncPoly R 1 := fun p => if p.1 = 0 then 1 else 1
        let td2 : TruncPoly R 2 := fun p =>
          if p.1 = 0 then 1 else if p.1 = 1 then natCastR R 3 * invFact 2 else 1
        let td3 : TruncPoly R 3 := fun p =>
          if p.1 = 0 then 1
          else if p.1 = 1 then natCastR R 2
          else if p.1 = 2 then natCastR R 11 * invFact 3
          else 1
        mukaiPairing td1 (chO invFact k) (chO invFact ℓ) = (ℓ - k) + 1 ∧
        natCastR R 2 * mukaiPairing td2 (chO invFact k) (chO invFact ℓ) =
          ((ℓ - k) + natCastR R 2) * ((ℓ - k) + 1) ∧
        natCastR R 6 * mukaiPairing td3 (chO invFact k) (chO invFact ℓ) =
          ((ℓ - k) + natCastR R 3) * ((ℓ - k) + natCastR R 2) * ((ℓ - k) + 1)) := by
  intro R inst v hv k l
  have h0 := hv 0 (by decide)
  have h1 := hv 1 (by decide)
  have h2 := hv 2 (by decide)
  have h3 := hv 3 (by decide)
  norm_num [cast, fac, Nat.factorial] at h0 h1 h2 h3
  dsimp only
  erw [pairing (n := 1) v hv (by decide), pairing (n := 2) v hv (by decide),
    pairing (n := 3) v hv (by decide)]
  norm_num [truncMul, sumNat, chO, pw, cast, h0, h1]
  constructor
  · ring
  constructor
  · linear_combination ((l-k)^2 + 3*(l-k)) * h2
  · linear_combination 6*(l-k)^2 * h2 + ((l-k)^3 + 11*(l-k)) * h3

end OMA.Aux_mo_358938

open OMA.Aux_mo_358938 in
theorem OMA.solution : type_of% @OMA.S_mo_358938.main := by
  exact ⟨part0, part1, part2, part3⟩
