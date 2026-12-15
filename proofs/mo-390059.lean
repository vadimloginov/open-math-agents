import OMAStatements.S_mo_390059
import Mathlib

-- Problem: mo-390059
-- Upstream: https://mathoverflow.net/questions/390059
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_390059
open OMA.S_mo_390059

lemma convertSum (p : ℕ) [Fact p.Prime] (f : ℕ → ℕ) (g : ZMod p → ℤ)
    (h : ∀ i : ℕ, (f i : ℤ) = g i) :
    (((List.range p).map f).sum : ℤ) = ∑ x, g x := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Nat.cast_sum]
  refine Finset.sum_bij' (fun i _ => (i : ZMod p)) (fun x _ => x.val)
    (by simp) (fun x _ => Finset.mem_range.mpr x.val_lt) ?_ ?_ (fun i _ => h i)
  · intro i hi
    exact (ZMod.val_natCast p i).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hi))
  · simp

lemma countList (s : List ℕ) (b : ℕ → Bool) :
    s.countP b = (s.map (fun i => if b i then 1 else 0)).sum := by
  induction s with
  | nil => simp
  | cons i s ih => simp [List.countP_cons, ih, add_comm]

lemma roots (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (x : ℕ) :
    (countY p x : ℤ) = quadraticChar (ZMod p) ((x : ZMod p)^3 - x) + 1 := by
  rw [← quadraticChar_card_sqrts (by rw [ZMod.ringChar_zmod_n]; omega),
    Set.toFinset_ofPred, ← Finset.sum_boole, countY, countList]
  apply convertSum
  intro i
  have he : (i * i + x) % p = (x * x * x) % p ↔
      (i : ZMod p)^2 = (x : ZMod p)^3 - x := by
    change Nat.ModEq p _ _ ↔ _
    rw [← ZMod.natCast_eq_natCast_iff, eq_sub_iff_add_eq]
    simp [pow_succ]
  simp [he]

lemma vanish (p : ℕ) (pr : p.Prime) (hp : p % 4 = 3) : traceE p = 0 := by
  let : Fact p.Prime := ⟨pr⟩
  let f := fun x : ZMod p => quadraticChar (ZMod p) (x^3 - x)
  have hn : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by rw [ZMod.exists_sq_eq_neg_one_iff]; simp [hp])
  have hf (x : ZMod p) : f (-x) = -f x := by
    unfold f
    rw [show (-x)^3 - -x = -1 * (x^3 - x) by ring, map_mul, hn, neg_one_mul]
  have hs := Equiv.sum_comp (Equiv.neg (ZMod p)) f
  change ∑ x, f (-x) = ∑ x, f x at hs
  simp only [hf, Finset.sum_neg_distrib] at hs
  have hz : ∑ x, f x = 0 := by omega
  unfold traceE countAffineE
  rw [convertSum p _ (fun x => f x + 1) (roots p hp), Finset.sum_add_distrib, hz]
  simp [ZMod.card]

lemma examples : traceE 5 = -2 ∧ traceE 13 = 6 ∧ traceE 17 = 2 := by
  decide +kernel

end OMA.Aux_mo_390059

open OMA.S_mo_390059 OMA.Aux_mo_390059

theorem OMA.solution : type_of% @OMA.S_mo_390059.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro l a hl ha
    constructor
    · exact fun h e => h (e ▸ dvd_zero _)
    · intro h d
      obtain ⟨k, rfl⟩ := d
      have hk : k ≠ 0 := by intro e; simp [e] at h
      have hk' : 1 ≤ k * k := by
        rcases lt_or_gt_of_ne hk with h1 | h1
        · nlinarith [show k ≤ -1 by omega]
        · nlinarith [show 1 ≤ k by omega]
      have hl' : (5 : ℤ) ≤ l := by omega
      nlinarith [mul_le_mul_of_nonneg_left hk' (sq_nonneg (l : ℤ))]
  · intro l a hl ha
    rw [IsLOrdinary, not_not]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k * k ≤ 4 := by
        apply le_of_mul_le_mul_left _ (show (0 : ℤ) < l * (l : ℤ) by positivity)
        nlinarith
      have h1 : -2 ≤ k := by by_contra! h; nlinarith
      have h2 : k ≤ 2 := by by_contra! h; nlinarith
      interval_cases k <;> simp [mul_comm]
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · intro l b a hl
    have h := Nat.prime_iff_prime_int.mp hl
    cases b
    · simp only [baseChangeCoeff, Bool.false_eq_true, if_false, IsLOrdinary,
        dvd_sub_left (dvd_mul_left (l : ℤ) 2), h.dvd_mul, or_self]
    · rfl
  · intro l a ha
    refine ⟨ha, ?_⟩
    change (a * a - 2 * (l : ℤ)) * (a * a - 2 * (l : ℤ)) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left ha (mul_self_nonneg a)]
  · intro l hl hm
    rw [vanish l hl hm]
    simp [baseChangeCoeff, IsLOrdinary]
  · intro N
    obtain ⟨l, h, hl, hm⟩ := Nat.forall_exists_prime_gt_and_modEq N
      (q := 4) (a := 3) (by decide) (by decide)
    have he : l % 4 = 3 := hm
    refine ⟨l, h.le, hl, he, ?_⟩
    rw [vanish l hl he]
    simp [baseChangeCoeff, IsLOrdinary]
  · obtain ⟨h, i, j⟩ := examples
    rw [h, i, j]
    unfold IsLOrdinary
    decide
