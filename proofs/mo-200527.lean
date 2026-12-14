import OMAStatements.S_mo_200527
import Mathlib

-- Problem: mo-200527
-- Upstream: https://mathoverflow.net/questions/200527
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial OMA.S_mo_200527
namespace OMA.Aux_mo_200527

lemma principal {R S : Type} [CommRing R] [CommRing S] (q : R →+* S)
    (P Q A B : R) (h : q (A * P + B * Q) = 0) (u : IsUnit A) :
    Ideal.map q (Ideal.span ({P, Q} : Set R)) = Ideal.span ({q Q} : Set S) := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    Ideal.span_pair_eq_span_right_iff_dvd, ← (u.map q).dvd_mul_left]
  rw [map_add, map_mul, map_mul] at h
  rw [eq_neg_of_add_eq_zero_left h]
  exact dvd_neg.mpr (dvd_mul_left _ _)

variable {k : Type} [Field k]

lemma thick (i j : Fin 4) (hij : i ≠ j) (a b : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    ¬ IsReduced (MvPolynomial (Fin 4) k ⧸
      Ideal.span ({X i ^ a, X j ^ b} : Set (MvPolynomial (Fin 4) k))) := by
  intro hr
  let I := Ideal.span ({X i ^ a, X j ^ b} : Set (MvPolynomial (Fin 4) k))
  have hn : IsNilpotent (Ideal.Quotient.mk I (X i)) := by
    refine ⟨a, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  let f := aeval (R := k) (fun l : Fin 4 => if l = i then X i else (0 : MvPolynomial (Fin 4) k))
  have h := Ideal.mem_map_of_mem f (Ideal.Quotient.eq_zero_iff_mem.mp hn.eq_zero)
  simp only [I, f, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_pow,
    aeval_X, if_neg hij.symm, zero_pow (by omega : b ≠ 0),
    Ideal.span_pair_zero, Ideal.mem_span_singleton] at h
  have hp : Prime (X i : MvPolynomial (Fin 4) k) := X_prime
  have : a ≤ 1 := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp (by simpa using h)
  omega

lemma chart (i j : Fin 3) (hne : i ≠ j) (a b : ℕ) (ha : 1 ≤ a)
    (B : MvPolynomial (Fin 3) k) :
    let F := X j ^ b + X i ^ a * B
    let q := Ideal.Quotient.mk (Ideal.span ({F} : Set _))
    ∃ g ∈ nonZeroDivisors _, Ideal.map q (Ideal.span ({X i ^ a, X j ^ b} : Set _)) =
      Ideal.span ({g} : Set _) := by
  intro F q
  refine ⟨q (X i ^ a), ?_, ?_⟩
  · have hp : Prime (X i : MvPolynomial (Fin 3) k) := X_prime
    have hc : IsRelPrime (X i) F := by
      apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
      intro h
      have hd : X i ∣ (X i : MvPolynomial (Fin 3) k) ^ a * B :=
        dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      exact hne (X_dvd_X.mp (hp.dvd_of_dvd_pow ((dvd_add_left hd).mp h)))
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    unfold q at hx
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hc.symm.pow_right.dvd_of_dvd_mul_right hx
  · rw [Ideal.span_pair_comm]
    apply principal q _ _ 1 B _ isUnit_one
    rw [one_mul, mul_comm B]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))

def good (F : MvPolynomial (Fin 3) k) (I : Ideal (MvPolynomial (Fin 3) k)) : Prop :=
  let q := Ideal.Quotient.mk (Ideal.span ({F} : Set _))
  ∃ g ∈ nonZeroDivisors _, Ideal.map q I = Ideal.span ({g} : Set _)

lemma charts (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsEffectiveCartierOnHypersurface (curveIdeal (k := k) a b)
      (hypersurfacePoly a b n) := by
  intro i
  change good (dehomog i (hypersurfacePoly (k := k) a b n)) (Ideal.map (dehomog i) (curveIdeal a b))
  simp only [curveIdeal, hypersurfacePoly, Ideal.map_span (dehomog i),
    Set.image_insert_eq, Set.image_singleton, map_add, map_mul, map_pow]
  have same : dehomog (k := k) i (X i) = 1 := by
    simp [dehomog]
  have other (j : Fin 3) : dehomog (k := k) i (X (i.succAbove j)) = X j := by
    simp [dehomog]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · rw [same, one_pow, Ideal.span_pair_eq_span_left_iff_dvd.mpr (one_dvd _)]
    refine ⟨1, one_mem _, ?_⟩
    rw [Ideal.map_span, Set.image_singleton, map_one]
  · rw [same, one_pow, Ideal.span_pair_eq_span_right_iff_dvd.mpr (one_dvd _)]
    refine ⟨1, one_mem _, ?_⟩
    rw [Ideal.map_span, Set.image_singleton, map_one]
  · have h0 : dehomog (k := k) 2 (X 0) = X 0 := other 0
    have h1 : dehomog (k := k) 2 (X 1) = X 1 := other 1
    rw [same, h0, h1, one_pow, mul_one]
    exact chart 0 1 (by decide) a b ha _
  · have h0 : dehomog (k := k) 3 (X 0) = X 0 := other 0
    have h1 : dehomog (k := k) 3 (X 1) = X 1 := other 1
    rw [same, h0, h1, one_pow, mul_one, add_comm, Ideal.span_pair_comm (x := X 0 ^ a)]
    exact chart 1 0 (by decide) b a hb _

lemma twiceSum (n : ℕ) (c : ℤ) :
    2 * (∑ i ∈ Finset.range n, (c - (i : ℤ))) = n * (2 * c - n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma count (a b t : ℕ) (ht : a + b ≤ t + 2) :
    (2 * hilbCount a b t : ℤ) =
      2 * (a : ℤ) * b * t + (a : ℤ) * b * (4 - a - b) := by
  have he : (hilbCount a b t : ℤ) =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, ((t : ℤ) + 1 - i - j) := by
    unfold hilbCount
    push_cast
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    split <;> omega
  rw [he, Finset.mul_sum]
  simp_rw [twiceSum]
  have aux (i : ℕ) : (2 * ((t : ℤ) + 1 - i) - b + 1) =
      (3 - b : ℤ) + 2 * ((t : ℤ) - i) := by ring
  simp_rw [aux]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, twiceSum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end OMA.Aux_mo_200527

open OMA.Aux_mo_200527

theorem OMA.solution : type_of% @OMA.S_mo_200527.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R inst P Q A B F q
    have h : q (A * P + B * Q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
    refine ⟨Ideal.mem_span_pair.mpr ⟨A, B, rfl⟩, principal q P Q A B h, ?_⟩
    rw [Ideal.span_pair_comm]
    exact principal q Q P B A (by rwa [add_comm])
  · intro k inst a b ha hb
    constructor
    · rintro (h | h)
      · exact thick 0 1 (by decide) a b h hb
      · unfold curveIdeal
        rw [Ideal.span_pair_comm]
        exact thick 1 0 (by decide) b a h ha
    intro n hn
    refine ⟨?_, ?_, ?_, charts a b n ha hb⟩
    · apply Ideal.mem_span_pair.mpr
      exact ⟨X 3 ^ (n - a), X 2 ^ (n - b), by unfold hypersurfacePoly; ring⟩
    · have h (i j : Fin 4) (m : ℕ) (hm : m ≤ n) :
          (X i ^ m * X j ^ (n - m) : MvPolynomial (Fin 4) k).IsHomogeneous n := by
        simpa [Nat.add_sub_of_le hm] using
          (((isHomogeneous_X k i).pow m).mul ((isHomogeneous_X k j).pow (n - m)))
      exact (h 1 2 b (by omega)).add (h 0 3 a (by omega))
    · intro he
      have hh := congrArg (eval (fun i : Fin 4 => if i = 0 then (0 : k) else 1)) he
      simp [hypersurfacePoly, zero_pow (by omega : a ≠ 0)] at hh
  · intro a b
    exact ⟨count a b, fun n => by ring⟩
