import OMAStatements.S_mo_60219
import Mathlib

-- Problem: mo-60219
-- Upstream: https://mathoverflow.net/questions/60219
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_60219

def N (S : Finset ℕ) (x : ℚ) : ℚ := |x| * ∏ p ∈ S, padicNorm p x

lemma mult {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (x y : ℚ) :
    N S (x * y) = N S x * N S y := by
  unfold N
  rw [abs_mul, mul_mul_mul_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => by
    have := Fact.mk (h p hp)
    exact padicNorm.mul _ _

lemma natN {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (m : ℕ) (hm : m ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S) : N S m = 1 := by
  induction m using induction_on_primes with
  | zero => contradiction
  | one => simp [N]
  | prime_mul p a hp ih =>
    have ha := ih (right_ne_zero_of_mul hm) (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd p))
    rw [Nat.cast_mul, mult h, ha, mul_one]
    have := Fact.mk hp
    unfold N
    rw [Finset.prod_eq_single_of_mem p (hs p hp (dvd_mul_right _ _)), padicNorm.padicNorm_p hp.one_lt,
      abs_of_nonneg (Nat.cast_nonneg _), mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero)]
    intro q hq hn
    have := Fact.mk (h q hq)
    exact padicNorm.padicNorm_of_prime_of_ne hn

lemma lower {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (x : ℚ) (hx : x ≠ 0)
    (hu : ∀ p : ℕ, p.Prime → p ∉ S → padicNorm p x ≤ 1) : 1 ≤ N S x := by
  let T := S ∪ x.num.natAbs.primeFactors ∪ x.den.primeFactors
  have ht : ∀ p ∈ T, p.Prime := by
    intro p hp
    simp only [T, Finset.mem_union] at hp
    rcases hp with (hs | hn) | hd
    · exact h p hs
    · exact Nat.prime_of_mem_primeFactors hn
    · exact Nat.prime_of_mem_primeFactors hd
  have hn : x.num.natAbs ≠ 0 := by simp [hx]
  have hnum := natN ht _ hn (fun p hp hd =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)))
  have hden := natN ht _ x.den_ne_zero (fun p hp hd =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hd, x.den_ne_zero⟩))
  have he : N T x = 1 := by
    rw [← mul_one (N T x), ← hden, ← mult ht, Rat.mul_den_eq_num, hden]
    rw [Nat.cast_natAbs, Int.cast_abs] at hnum
    rcases le_total 0 (x.num : ℚ) with hl | hl
    · rwa [abs_of_nonneg hl] at hnum
    · rw [abs_of_nonpos hl] at hnum
      simpa only [N, abs_neg, padicNorm.neg] using hnum
  rw [← he]
  unfold N
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hs : S ⊆ T := fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  rw [← Finset.prod_sdiff hs]
  apply mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => padicNorm.nonneg _)
  exact Finset.prod_le_one (fun _ _ => padicNorm.nonneg _) fun p hp =>
    hu p (ht p (Finset.mem_sdiff.mp hp).1) (Finset.mem_sdiff.mp hp).2

end OMA.Aux_mo_60219

open OMA.Aux_mo_60219 OMA.S_mo_60219

theorem OMA.solution : type_of% @OMA.S_mo_60219.main := by
  refine ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro S h n hn x hv hu
  have hl := lower h (∑ i, x i) (hv _ Finset.univ_nonempty) (by
    intro p hp hs
    have := Fact.mk hp
    exact padicNorm.sum_le Finset.univ_nonempty fun i _ => (hu i p hp hs).le)
  have hr : 1 ≤ SumNorm S x := by
    unfold SumNorm
    unfold N at hl
    exact_mod_cast hl
  apply lt_of_lt_of_le _ hr
  rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by exact neg_neg_of_pos (by exact_mod_cast hn : (0 : ℝ) < n))
