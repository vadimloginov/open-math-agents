import OMAStatements.S_mo_347828
import Mathlib

-- Problem: mo-347828
-- Upstream: https://mathoverflow.net/questions/347828
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P347828
open OMA.S_mo_347828

def ZeroD (C : IntCochainComplex) : Prop := ∀ k x, C.d k x = (C.obj (k+1)).zero

theorem zeroD_shift (C : IntCochainComplex) (h : ZeroD C) (s : Int) : ZeroD (shiftComplex C s) := by
  intro k x
  have e : ∀ {a b : Int} (e : a = b), e ▸ (C.obj a).zero = (C.obj b).zero := by
    intro _ _ e; cases e; rfl
  show (Int.add_assoc s k 1) ▸ C.d (s + k) x = _
  rw [h (s+k) x]
  exact e (Int.add_assoc s k 1)

theorem exZ (A : AbGroupData) (h : A = ZAb) : ∃ x : A.carrier, x ≠ A.zero := by
  subst h
  exact ⟨(1 : Int), fun h => absurd (show (1:Int) = 0 from h) (by decide)⟩

theorem subT (A : AbGroupData) (h : A = TrivialAb) (x y : A.carrier) : x = y := by
  subst h; rfl

theorem nonzero_of (C : IntCochainComplex) (h : ZeroD C) (k : Int) (hk : C.obj k = ZAb) :
    HasNonzeroCohomology C k := by
  intro H
  obtain ⟨x, hx⟩ := exZ _ hk
  have hm : (k - 1) + 1 = k := by omega
  obtain ⟨y, hy⟩ := H (k-1) hm x (h k x)
  apply hx
  rw [← hy, h (k-1) y]
  have e : ∀ {a b : Int} (e : a = b), e ▸ (C.obj a).zero = (C.obj b).zero := by
    intro _ _ e; cases e; rfl
  exact e hm

theorem zero_of (C : IntCochainComplex) (k : Int) (hk : C.obj k = TrivialAb) :
    HasZeroCohomology C k := by
  intro m hm x _
  exact ⟨(C.obj m).zero, subT _ hk _ _⟩

theorem zeroD_pt : ZeroD ptComplex := fun _ _ => rfl
theorem zeroD_sph (n : Nat) : ZeroD (sphereComplex n) := fun _ _ => rfl

theorem part1a : IsPerverseAtPoint (shiftComplex nearby1Stalk (-1)) := by
  constructor
  · apply nonzero_of _ (zeroD_shift _ (zeroD_shift _ zeroD_pt _) _)
    rfl
  · intro k hk
    apply zero_of
    show (if (1 + (-1 + k) : Int) = 0 then ZAb else TrivialAb) = TrivialAb
    rw [if_neg (by omega)]

theorem part1b (r : Nat) (hr : 2 ≤ r) :
      HasNonzeroCohomology (naiveNearbyStalk r) (-(r : Int)) ∧
      HasNonzeroCohomology (naiveNearbyStalk r) ((r : Int) - 1) ∧
      ((r : Int) - 1) - (-(r : Int)) ≥ 3 ∧
      ∀ s : Int, ¬ IsPerverseAtPoint (shiftComplex (naiveNearbyStalk r) s) := by
  have hz : ZeroD (naiveNearbyStalk r) := zeroD_shift _ (zeroD_sph _) _
  have ho : ∀ k : Int, (k = -(r:Int) ∨ k = (r:Int) - 1) → (naiveNearbyStalk r).obj k = ZAb := by
    intro k hk
    show (if ((r:Int) + k = 0 ∨ (r:Int) + k = ((2 * r - 1 : Nat) : Int)) then ZAb else TrivialAb) = ZAb
    rw [if_pos (by omega)]
  refine ⟨nonzero_of _ hz _ (ho _ (Or.inl rfl)), nonzero_of _ hz _ (ho _ (Or.inr rfl)), by omega, ?_⟩
  intro s hs
  have key : ∀ k : Int, (s + k = -(r:Int) ∨ s + k = (r:Int) - 1) → k = 0 := by
    intro k hk
    apply Classical.byContradiction
    intro h0
    exact nonzero_of _ (zeroD_shift _ hz s) k (ho (s+k) hk) (hs.2 k h0)
  have h1 := key (-(r:Int) - s) (by omega)
  have h2 := key ((r:Int) - 1 - s) (by omega)
  omega

theorem sum_congr {r : Nat} (f g : Fin r → Int) (h : ∀ i, f i = g i) (k : Nat) (hk : k ≤ r) :
    sumFinUpTo f k hk = sumFinUpTo g k hk := by
  rw [funext h]

theorem sum_zero {r : Nat} (f : Fin r → Int) (h : ∀ i, f i = 0) (k : Nat) (hk : k ≤ r) :
    sumFinUpTo f k hk = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumFinUpTo, ih, h]

theorem sum_add {r : Nat} (f g : Fin r → Int) (k : Nat) (hk : k ≤ r) :
    sumFinUpTo (fun i => f i + g i) k hk = sumFinUpTo f k hk + sumFinUpTo g k hk := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFinUpTo, ih]; omega

theorem sum_neg {r : Nat} (f : Fin r → Int) (k : Nat) (hk : k ≤ r) :
    sumFinUpTo (fun i => - f i) k hk = - sumFinUpTo f k hk := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFinUpTo, ih]; omega

theorem sum_mul {r : Nat} (a : Int) (f : Fin r → Int) (k : Nat) (hk : k ≤ r) :
    sumFinUpTo (fun i => a * f i) k hk = a * sumFinUpTo f k hk := by
  induction k with
  | zero => simp [sumFinUpTo]
  | succ k ih => simp only [sumFinUpTo, ih, Int.mul_add]

theorem sum_swap {r : Nat} (F : Fin r → Fin r → Int) (k l : Nat) (hk : k ≤ r) (hl : l ≤ r) :
    sumFinUpTo (fun i => sumFinUpTo (fun j => F i j) l hl) k hk =
    sumFinUpTo (fun j => sumFinUpTo (fun i => F i j) k hk) l hl := by
  induction k with
  | zero => simp only [sumFinUpTo]; exact (sum_zero _ (fun _ => rfl) _ _).symm
  | succ k ih => simp only [sumFinUpTo, ih, sum_add]

theorem sum_antisymm {r : Nat} (F : Fin r → Fin r → Int) (h : ∀ i j, F i j = - F j i)
    (k : Nat) (hk : k ≤ r) :
    sumFinUpTo (fun i => sumFinUpTo (fun j => F i j) k hk) k hk = 0 := by
  have h1 := sum_swap F k k hk hk
  have h2 : sumFinUpTo (fun j => sumFinUpTo (fun i => F i j) k hk) k hk =
      - sumFinUpTo (fun i => sumFinUpTo (fun j => F i j) k hk) k hk := by
    rw [← sum_neg]
    apply sum_congr
    intro j
    rw [← sum_neg]
    apply sum_congr
    intro i
    exact h i j
  omega

theorem count_clear {r : Nat} (mask : Fin r → Bool) (i : Fin r) (hi : mask i = true)
    (k : Nat) (hk : k ≤ r) :
    countTrueUpTo (clearBit mask i) k hk + (if i.val < k then 1 else 0) = countTrueUpTo mask k hk := by
  induction k with
  | zero => simp [countTrueUpTo]
  | succ k ih =>
    have ih := ih (Nat.le_of_succ_le hk)
    simp only [countTrueUpTo]
    by_cases h : i.val = k
    · have e : (⟨k, hk⟩ : Fin r) = i := Fin.ext h.symm
      have c : clearBit mask i i = false := by simp [clearBit]
      rw [e, c, hi]
      rw [if_neg (by omega)] at ih
      rw [if_pos (show i.val < k+1 by omega)]
      simp; omega
    · have e : (⟨k, hk⟩ : Fin r) ≠ i := fun e => h (by rw [← e])
      have c : clearBit mask i ⟨k, hk⟩ = mask ⟨k, hk⟩ := by simp [clearBit, e]
      rw [c]
      by_cases h2 : i.val < k
      · rw [if_pos h2] at ih
        rw [if_pos (show i.val < k+1 by omega)]; omega
      · rw [if_neg h2] at ih
        rw [if_neg (show ¬ i.val < k+1 by omega)]; omega

theorem alt_succ (n : Nat) : altSign (n+1) = - altSign n := by
  unfold altSign
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]; rfl

theorem clear_comm {r : Nat} (mask : Fin r → Bool) (i j : Fin r) :
    clearBit (clearBit mask i) j = clearBit (clearBit mask j) i := by
  funext x
  simp only [clearBit]
  by_cases h1 : x = i <;> by_cases h2 : x = j <;> simp [h1, h2]

def T {r : Nat} (c : (Fin r → Bool) → Int) (mask : Fin r → Bool) (i j : Fin r) : Int :=
  if mask i then altSign (countTrueUpTo mask i.val (Nat.le_of_lt i.isLt)) *
    (if clearBit mask i j then
      altSign (countTrueUpTo (clearBit mask i) j.val (Nat.le_of_lt j.isLt)) *
        c (clearBit (clearBit mask i) j) else 0) else 0

theorem T_lt {r : Nat} (c : (Fin r → Bool) → Int) (mask : Fin r → Bool) (i j : Fin r)
    (hij : i.val < j.val) : T c mask i j = - T c mask j i := by
  have hne : j ≠ i := fun e => by rw [e] at hij; omega
  have hne' : i ≠ j := fun e => hne e.symm
  have c1 : clearBit mask i j = mask j := by simp [clearBit, hne]
  have c2 : clearBit mask j i = mask i := by simp [clearBit, hne']
  unfold T
  rw [c1, c2]
  by_cases hi : mask i = true
  · by_cases hj : mask j = true
    · have h1 := count_clear mask i hi j.val (Nat.le_of_lt j.isLt)
      have h2 := count_clear mask j hj i.val (Nat.le_of_lt i.isLt)
      rw [if_pos hij] at h1
      rw [if_neg (by omega), Nat.add_zero] at h2
      rw [if_pos hi, if_pos hj, if_pos hj, if_pos hi, ← h1, h2, alt_succ, clear_comm mask j i]
      rw [Int.neg_mul, Int.neg_neg, Int.mul_left_comm]
    · simp [hj]
  · simp [hi]

theorem T_anti {r : Nat} (c : (Fin r → Bool) → Int) (mask : Fin r → Bool) (i j : Fin r) :
    T c mask i j = - T c mask j i := by
  by_cases h : i.val < j.val
  · exact T_lt c mask i j h
  · by_cases h' : j.val < i.val
    · rw [T_lt c mask j i h']; omega
    · have e : i = j := Fin.ext (by omega)
      subst e
      have : T c mask i i = 0 := by
        unfold T
        have c1 : clearBit mask i i = false := by simp [clearBit]
        rw [c1]; simp
      rw [this]; rfl

theorem dd {r : Nat} (c : (Fin r → Bool) → Int) (mask : Fin r → Bool) :
    cechDiff r (cechDiff r c) mask = 0 := by
  rw [← sum_antisymm (T c mask) (T_anti c mask) r (Nat.le_refl r)]
  show sumFinUpTo _ r _ = _
  apply sum_congr
  intro i
  unfold T
  by_cases hi : mask i = true
  · simp only [if_pos hi]
    rw [sum_mul]; rfl
  · simp only [if_neg hi]
    exact (sum_zero _ (fun _ => rfl) _ _).symm

theorem diff_cochain (r : Nat) (m : Fin r → Int) (q : Int) (c : (Fin r → Bool) → Int)
    (h : IsCechCochain r m q c) : IsCechCochain r m (q + 1) (cechDiff r c) := by
  intro mask hm
  apply sum_zero
  intro i
  by_cases hi : mask i = true
  · rw [if_pos hi, h (clearBit mask i), Int.mul_zero]
    rcases hm with hm | hm
    · left
      have h1 := count_clear mask i hi r (Nat.le_refl r)
      rw [if_pos i.isLt] at h1
      omega
    · right
      intro H
      apply hm
      intro j hj
      have := H j hj
      simp only [clearBit] at this
      by_cases e : j = i
      · rw [e]; exact hi
      · rw [if_neg e] at this; exact this
  · rw [if_neg hi]

theorem count_full {r : Nat} (mask : Fin r → Bool) (h : ∀ i, mask i = true) (k : Nat) (hk : k ≤ r) :
    countTrueUpTo mask k hk = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [countTrueUpTo, ih, h]

theorem count_le {r : Nat} (mask : Fin r → Bool) (k : Nat) (hk : k ≤ r) :
    countTrueUpTo mask k hk ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := ih (Nat.le_of_succ_le hk)
    simp only [countTrueUpTo]
    split <;> omega

theorem part2c (r : Nat) :
      ∃ c : (Fin r → Bool) → Int,
        IsCechCochain r (fun _ => -1) ((r : Int) - 1) c ∧
        (∀ mask : Fin r → Bool, cechDiff r c mask = 0) ∧
        (∀ b : (Fin r → Bool) → Int,
          IsCechCochain r (fun _ => -1) ((r : Int) - 2) b →
          ∃ mask : Fin r → Bool, cechDiff r b mask ≠ c mask) := by
  refine ⟨fun mask => if ∀ i, mask i = true then 1 else 0, ?_, ?_, ?_⟩
  · intro mask hm
    apply if_neg
    intro hf
    rcases hm with hm | hm
    · apply hm
      rw [count_full mask hf]; omega
    · exact hm (fun i _ => hf i)
  · intro mask
    apply sum_zero
    intro i
    have : ¬ ∀ j, clearBit mask i j = true := by
      intro H
      have := H i
      simp [clearBit] at this
    simp only [if_neg this, Int.mul_zero]
    split <;> rfl
  · intro b hb
    refine ⟨fun _ => true, ?_⟩
    have hb0 : ∀ mask, b mask = 0 := by
      intro mask
      apply hb
      by_cases hf : ∀ i, mask i = true
      · left
        rw [count_full mask hf]; omega
      · right
        intro H
        exact hf (fun i => H i (show (-1 : Int) < 0 by decide))
    have h0 : cechDiff r b (fun _ => true) = 0 := by
      apply sum_zero
      intro i
      rw [hb0]; simp
    rw [h0]
    simp

theorem part4a (r : Nat) (x u v : Fin r → Int) (hx : NonZeroVec r x)
    (hu : Collinear r x u) (hv : Collinear r x v) : Collinear r u v := by
  intro i j
  obtain ⟨k, hk⟩ := hx
  have h1 := hu k i
  have h2 := hv k j
  have h3 := hu k j
  have h4 := hv k i
  apply Int.eq_of_mul_eq_mul_left hk
  apply Int.eq_of_mul_eq_mul_left hk
  calc x k * (x k * (u i * v j)) = (x k * u i) * (x k * v j) := by
        simp only [Int.mul_left_comm, Int.mul_comm]
    _ = (x k * u j) * (x k * v i) := by
        rw [h1, h2, h3, h4]
        simp only [Int.mul_left_comm, Int.mul_comm]
    _ = _ := by simp only [Int.mul_left_comm, Int.mul_comm]

theorem limit (r : Nat) (e : Fin r → Int) (t : Int) (ht : t ≠ 0) (q : BlowUpPoint r)
    (hq : q.base = (fun i => t * e i)) : Collinear r q.dir e := by
  intro i j
  have h := q.incident j i
  rw [hq] at h
  apply Int.eq_of_mul_eq_mul_left ht
  simp only [Int.mul_assoc] at h
  rw [Int.mul_comm (q.dir i), Int.mul_comm (q.dir j)]
  exact h

def ev (r : Nat) (a : Fin r) : BlowUpPoint r where
  base := fun _ => 0
  dir := fun i => if i = a then 1 else 0
  dir_nz := ⟨a, by simp⟩
  incident := fun i j => by simp

end OMA.P347828

open OMA.S_mo_347828 OMA.P347828 in
theorem OMA.solution : type_of% @OMA.S_mo_347828.main := by
  refine ⟨part1a, part1b, fun r m q c h => ⟨diff_cochain r m q c h, dd c⟩, ?_,
    fun r _ => part2c r, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro m q hq c hc mask
    apply hc
    left
    have := count_le mask 1 (Nat.le_refl 1)
    omega
  · intro a b x; simp only [deckAction1]; omega
  · intro n x h; simp only [deckAction1] at h; omega
  · intro r d h1 h2; omega
  · intro r x hx
    refine ⟨⟨⟨x, x, hx, fun i j => Int.mul_comm _ _⟩, rfl⟩, ?_⟩
    intro p q hp hq
    exact part4a r x _ _ hx (hp ▸ p.incident) (hq ▸ q.incident)
  · intro p q _ _ i j
    have : i = j := Fin.ext (by omega)
    rw [this]
  · intro r hr
    refine ⟨ev r ⟨0, by omega⟩, ev r ⟨1, by omega⟩, rfl, rfl,
      fun t ht q hq => limit r _ t ht q hq, fun t ht q hq => limit r _ t ht q hq, ?_⟩
    intro h
    have := h ⟨0, by omega⟩ ⟨1, by omega⟩
    simp [ev] at this
