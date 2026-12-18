import OMAStatements.S_mo_468409
import Mathlib

-- Problem: mo-468409
-- Upstream: https://mathoverflow.net/questions/468409
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_468409
open Finset OMA.S_mo_468409
variable {p q : ℕ}

lemma moments (hp : 1 ≤ p) :
    2 * (∑ x ∈ Ico 1 p, (x : ℤ)) = p * ((p : ℤ)-1) ∧
    6 * (∑ x ∈ Ico 1 p, (x : ℤ)^2) = p * ((p : ℤ)-1) * (2*p-1) := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [sum_Ico_succ_top hp, sum_Ico_succ_top hp]
    push_cast
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

lemma res (hp : 1 ≤ p) (h : q.Coprime p) {x : ℕ} (hx : x ∈ Ico 1 p) :
    x*q%p ∈ Ico 1 p := by
  refine mem_Ico.mpr ⟨?_, Nat.mod_lt _ hp⟩
  have hn : x*q%p ≠ 0 := fun e =>
    (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hx).1 (mem_Ico.mp hx).2)
      (h.symm.dvd_of_dvd_mul_right (Nat.dvd_iff_mod_eq_zero.mpr e))
  omega

lemma castR [NeZero p] (x q : ℕ) :
    ((x*q%p : ℕ) : ZMod p) = x * (q : ZMod p) := by
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_mul]

lemma perm (hp : 1 ≤ p) (h : q.Coprime p) (f : ℕ → ℤ) :
    (∑ x ∈ Ico 1 p, f (x*q%p)) = ∑ x ∈ Ico 1 p, f x := by
  let : NeZero p := ⟨by omega⟩
  have hi : Set.InjOn (fun x => x*q%p) ↑(Ico 1 p) := by
    intro x hx y hy e
    have eq := congrArg (Nat.cast : ℕ → ZMod p) (show x*q%p = y*q%p from e)
    rw [castR, castR] at eq
    have E := congrArg ZMod.val (((ZMod.isUnit_iff_coprime q p).mpr h).mul_right_cancel eq)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_Ico.mp hx).2,
      Nat.mod_eq_of_lt (mem_Ico.mp hy).2] using E
  have he : (Ico 1 p).image (fun x => x*q%p) = Ico 1 p :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hx => res hp h hx)
      (card_image_iff.mpr hi).ge
  exact (sum_image (f := f) hi).symm.trans (congrArg (fun s => ∑ x ∈ s, f x) he)

def F (p q : ℕ) (x : ℕ) : ℤ := ↑(x*q/p)
def R (p q : ℕ) (x : ℕ) : ℤ := ↑(x*q%p)

lemma splitR (p q x : ℕ) : (p : ℤ)*F p q x = x*(q : ℤ)-R p q x := by
  unfold F R
  rw [eq_sub_iff_add_eq, add_comm]
  exact_mod_cast Nat.mod_add_div (x*q) p

lemma cut (hp : 1 ≤ p) (hq : 1 ≤ q) {x : ℕ} (hx : x ∈ Ico 1 p) :
    (Ico 1 q).filter (fun y => y*p ≤ x*q) = Ico 1 (x*q/p+1) := by
  have ht := (Nat.div_lt_iff_lt_mul hp).mpr
    (show x*q < q*p by rw [mul_comm q]; exact Nat.mul_lt_mul_of_pos_right (mem_Ico.mp hx).2 hq)
  ext y
  simp only [mem_filter, mem_Ico, ← Nat.le_div_iff_mul_le hp]
  omega

lemma rect (hp : 1 ≤ p) (hq : 1 ≤ q) (h : q.Coprime p) :
    (∑ x ∈ Ico 1 p, F p q x ^ 2) +
    (∑ y ∈ Ico 1 q, (2*(y : ℤ)-1)*F q p y) =
    ((p : ℤ)-1)*((q : ℤ)-1)^2 := by
  have odd (n : ℕ) (hn : 1 ≤ n) :
      (∑ y ∈ Ico 1 n, (2*(y : ℤ)-1)) = ((n : ℤ)-1)^2 := by
    rw [sum_sub_distrib, ← mul_sum, (moments hn).1, sum_const, Nat.card_Ico,
      nsmul_eq_mul, Nat.cast_sub hn]
    push_cast
    ring
  have a : (∑ x ∈ Ico 1 p, F p q x ^ 2) =
      ∑ x ∈ Ico 1 p, ∑ y ∈ Ico 1 q, if y*p ≤ x*q then 2*(y : ℤ)-1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter, cut hp hq hx, odd _ (Nat.succ_pos _)]
    simp [F]
  rw [a, sum_comm, ← sum_add_distrib, ← odd q hq, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have b : (2*(y : ℤ)-1)*F q p y =
      ∑ x ∈ Ico 1 p, if x*q ≤ y*p then 2*(y : ℤ)-1 else 0 := by
    rw [← sum_filter, cut hq hp hy, sum_const, Nat.card_Ico, nsmul_eq_mul]
    simp [F, mul_comm]
  rw [b, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ Ico 1 p, (2*(y : ℤ)-1) := by
      refine sum_congr rfl fun x hx => ?_
      have ne : x*q ≠ y*p := by
        intro e
        have := (mem_Ico.mp (res hp h hx)).1
        rw [e, Nat.mul_mod_left] at this
        omega
      rcases lt_or_gt_of_ne ne with hl|hl <;> simp [hl.le, hl.not_ge]
    _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one]

lemma sums (hp : 1 ≤ p) (h : q.Coprime p) :
    4 * (∑ x ∈ Ico 1 p, (x : ℤ)*R p q x) =
      dedekindSumScaled q p + (p : ℤ)^2*(p-1) := by
  have E : dedekindSumScaled q p =
      ∑ x ∈ Ico 1 p, (4*((x : ℤ)*R p q x) - 2*p*x - 2*p*R p q x + (p : ℤ)^2) := by
    refine sum_congr rfl fun x _ => ?_
    unfold R
    ring
  rw [E, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one]
  have e : (∑ x ∈ Ico 1 p, R p q x) = ∑ x ∈ Ico 1 p, (x : ℤ) := perm hp h _
  rw [e]
  linear_combination 2 * p * (moments hp).1

lemma first (hp : 1 ≤ p) (h : q.Coprime p) :
    6*(p : ℤ)^2*(∑ x ∈ Ico 1 p, F p q x ^ 2) =
    ((q : ℤ)^2+1)*p*(p-1)*(2*p-1) -
      3*q*(dedekindSumScaled q p + (p : ℤ)^2*(p-1)) := by
  have E : (p : ℤ)^2*(∑ x ∈ Ico 1 p, F p q x ^ 2) =
      ∑ x ∈ Ico 1 p, ((q : ℤ)^2*x^2 - 2*q*((x : ℤ)*R p q x) + R p q x ^ 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_pow, splitR]
    ring
  rw [mul_assoc, E, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have e : (∑ x ∈ Ico 1 p, R p q x ^ 2) = ∑ x ∈ Ico 1 p, (x : ℤ)^2 :=
    perm hp h (fun x => (x : ℤ)^2)
  rw [e]
  linear_combination ((q : ℤ)^2+1) * (moments hp).2 - 3*q * sums hp h

lemma second (hp : 1 ≤ p) (h : q.Coprime p) :
    6*(p : ℤ)*(∑ x ∈ Ico 1 p, (2*(x : ℤ)-1)*F p q x) =
    2*(q : ℤ)*p*(p-1)*(2*p-1) - 3*(q-1)*p*(p-1) -
      3*(dedekindSumScaled q p + (p : ℤ)^2*(p-1)) := by
  have E : (p : ℤ)*(∑ x ∈ Ico 1 p, (2*(x : ℤ)-1)*F p q x) =
      ∑ x ∈ Ico 1 p, (2*(q : ℤ)*x^2 - q*x - 2*((x : ℤ)*R p q x) + R p q x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, splitR]
    ring
  rw [mul_assoc, E, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum]
  have e : (∑ x ∈ Ico 1 p, R p q x) = ∑ x ∈ Ico 1 p, (x : ℤ) := perm hp h _
  rw [e]
  linear_combination 2*q * (moments hp).2 - 3*((q : ℤ)-1) * (moments hp).1 - 3 * sums hp h

lemma recip (hp : 1 ≤ p) (hq : 1 ≤ q) (h : q.Coprime p) :
    3 * (q : ℤ) ^ 2 * dedekindSumScaled q p + 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q =
        (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) := by
  linear_combination q * first hp h + (p : ℤ)^2 * second hq h.symm -
    6*(p : ℤ)^2*q * rect hp hq h

lemma divides (hp : 1 ≤ p) (h : q.Coprime p) :
    (p : ℤ) ∣ 3 * dedekindSumScaled q p := by
  refine ⟨2*q*((p : ℤ)-1)*(2*p-1) - 12*(∑ x ∈ Ico 1 p, (x : ℤ)*F p q x) -
    3*p*(p-1), ?_⟩
  have E : (p : ℤ)*(∑ x ∈ Ico 1 p, (x : ℤ)*F p q x) =
      ∑ x ∈ Ico 1 p, ((q : ℤ)*x^2 - x*R p q x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, splitR]
    ring
  rw [sum_sub_distrib, ← mul_sum] at E
  linear_combination 12 * E + 2*q * (moments hp).2 - 3 * sums hp h

lemma zeroSq (hp : 1 ≤ p) (hq : 1 ≤ q) (h : q.Coprime p)
    (hz : dedekindSumScaled q p = 0) : (q : ZMod p)^2 = -1 := by
  obtain ⟨k,hk⟩ := divides hq h.symm
  have E : (p : ℤ)*k = (p : ℤ)^2 + (q : ℤ)^2 + 1 - 3*p*q := by
    apply mul_left_cancel₀ (show (p : ℤ)*q ≠ 0 by positivity)
    have hr := recip hp hq h
    rw [hz] at hr
    linear_combination hr - (p : ℤ)^2 * hk
  have e := congrArg (Int.cast : ℤ → ZMod p) E
  push_cast at e
  simp only [ZMod.natCast_self, zero_mul, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_add, mul_zero, sub_zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm

def W (p x : ℕ) : ℤ := 2*(x : ℤ)-p

lemma valR [NeZero p] (x q : ℕ) :
    ((x : ZMod p)*q).val = x*q%p := by
  rw [← Nat.cast_mul, ZMod.val_natCast]

lemma negW [NeZero p] {x : ℕ} (hx : x ∈ Ico 1 p) :
    W p (-(x : ZMod p)).val = -W p x := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hx
  let : NeZero (x : ZMod p) := ⟨fun e =>
    Nat.not_dvd_of_pos_of_lt ha hb ((ZMod.natCast_eq_zero_iff x p).mp e)⟩
  unfold W
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hb,
    Nat.cast_sub hb.le]
  ring

variable {r : ℕ}

lemma negD (hp : 1 ≤ p) (h : q.Coprime p) (he : (r : ZMod p) = -q) :
    dedekindSumScaled r p = -dedekindSumScaled q p := by
  let : NeZero p := ⟨by omega⟩
  unfold dedekindSumScaled
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  change W p x * W p (x*r%p) = -(W p x * W p (x*q%p))
  rw [← valR, he, mul_neg, ← castR, negW (res hp h hx), mul_neg]

lemma invD (hp : 1 ≤ p) (h : q.Coprime p) (he : (q : ZMod p)*r = 1) :
    dedekindSumScaled q p = dedekindSumScaled r p := by
  let : NeZero p := ⟨by omega⟩
  refine Eq.trans ?_ (perm hp h (fun x => W p x * W p (x*r%p)))
  refine sum_congr rfl fun x hx => ?_
  change W p x * W p (x*q%p) = W p (x*q%p) * W p ((x*q%p)*r%p)
  rw [← valR (p := p) (x*q%p) r, castR, mul_assoc, he, mul_one, ZMod.val_natCast,
    Nat.mod_eq_of_lt (mem_Ico.mp hx).2, mul_comm]

lemma negInv (hp : 1 ≤ p) (h : q.Coprime p) (he : (q : ZMod p)*r = -1) :
    dedekindSumScaled r p = -dedekindSumScaled q p := by
  let : NeZero p := ⟨by omega⟩
  unfold dedekindSumScaled
  rw [← sum_neg_distrib]
  refine Eq.trans (perm hp h (fun x => W p x * W p (x*r%p))).symm ?_
  refine sum_congr rfl fun x hx => ?_
  change W p (x*q%p) * W p ((x*q%p)*r%p) = -(W p x * W p (x*q%p))
  rw [← valR (p := p) (x*q%p) r, castR, mul_assoc, he, mul_neg_one, negW hx,
    mul_neg, mul_comm]

lemma criterion (hp : 2 ≤ p) (h : q.Coprime p) :
    dedekindSumScaled q p = 0 ↔ (q : ZMod p)^2 = -1 := by
  have hq : 1 ≤ q := by
    by_contra! e
    have : q = 0 := by omega
    simp [this] at h
    omega
  constructor
  · exact zeroSq (by omega) hq h
  · intro e
    rw [sq] at e
    have := negInv (by omega) h e
    omega

lemma posD (hp : 5 ≤ p) : 0 < dedekindSumScaled 1 p := by
  have E : 3 * dedekindSumScaled 1 p = (p : ℤ)*(p-1)*(p-2) := by
    have H := sums (p := p) (by omega) (Nat.coprime_one_left p)
    have e : (∑ x ∈ Ico 1 p, (x : ℤ)*R p 1 x) = ∑ x ∈ Ico 1 p, (x : ℤ)^2 := by
      refine sum_congr rfl fun x hx => ?_
      simp [R, Nat.mod_eq_of_lt (mem_Ico.mp hx).2, sq]
    rw [e] at H
    linear_combination 2 * (moments (p := p) (by omega)).2 - 3 * H
  have : 0 < (p : ℤ)*(p-1)*(p-2) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  omega

end OMA.Aux_mo_468409

open OMA.Aux_mo_468409 OMA.S_mo_468409

theorem OMA.solution : type_of% @OMA.S_mo_468409.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q r hp h _
    have hp' : 1 ≤ p := by omega
    let : NeZero p := ⟨by omega⟩
    constructor
    · rintro ⟨he,hd⟩
      rcases he with e|e|e|e
      · exact Or.inl e
      · have := negD hp' h e
        have E := (criterion hp h).mp (by omega)
        right
        rw [e, mul_neg, ← sq, E, neg_neg]
      · exact Or.inr e
      · have := negInv hp' h e
        have E := (criterion hp h).mp (by omega)
        left
        apply ((ZMod.isUnit_iff_coprime q p).mpr h).mul_left_cancel
        rw [e, ← sq, E]
    · rintro (e|e)
      · refine ⟨Or.inl e, ?_⟩
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← valR (p := p) x r, e, valR]
      · exact ⟨Or.inr (Or.inr (Or.inl e)), invD hp' h e⟩
  · intro p q hp hq h
    exact ⟨recip hp hq h, divides hp h, fun h2 => criterion h2 h⟩
  · intro p a b hn he ht
    obtain ⟨u,hu⟩ := ht
    rcases he with e|e|e|e
    · exact Or.inl e
    · exfalso
      apply hn
      refine ⟨(u : ZMod p) * ↑(a⁻¹), ?_⟩
      rw [mul_pow, ← hu, e, mul_neg, neg_mul, ← sq, ← mul_pow, Units.mul_inv, one_pow]
    · exact Or.inr e
    · exact (hn ⟨u, hu.symm.trans e⟩).elim
  · intro p hp hs
    have e : ((p-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hn : (-1 : ZMod p) ≠ 1 := by
      intro he
      have hz : ((2 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_ofNat, ← one_add_one_eq_two]
        exact neg_eq_iff_add_eq_zero.mp he
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    have hd := negD (p := p) (by omega) (Nat.coprime_one_left p)
      (r := p-1) (by simpa using e)
    have hpos := posD hp
    refine ⟨Or.inr (Or.inl e), ?_, ?_, by omega, hpos⟩
    · obtain ⟨u,hu⟩ := hs
      exact ⟨u, by rw [one_mul, e, hu]⟩
    · simp [lensOrientHomeo, e, hn]
