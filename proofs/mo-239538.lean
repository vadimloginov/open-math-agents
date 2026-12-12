import OMAStatements.S_mo_239538
import Mathlib

-- Problem: mo-239538
-- Upstream: https://mathoverflow.net/questions/239538
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MvPolynomial


namespace OMA.Aux_mo_239538
open OMA.S_mo_239538
abbrev R := MvPolynomial (Fin 2) ℂ

lemma scale (q : ℂ) (i : ℕ) (A : R) :
    dil q (homogeneousComponent i A) = C (q ^ i) * homogeneousComponent i A := by
  rw [homogeneousComponent_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← (Finset.mem_filter.mp hd).2, dil, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    algebraMap_eq, map_pow, Finsupp.degree_apply]
  ring

lemma inj (q : ℂ) (hq : q ≠ 0) : Function.Injective (dil q) := by
  have h : (dil q⁻¹).comp (dil q) = AlgHom.id ℂ R := by
    ext i : 1
    simp only [AlgHom.comp_apply, dil, aeval_X, map_mul, aeval_C, algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]
  exact Function.LeftInverse.injective (g := dil q⁻¹) (fun x => DFunLike.congr_fun h x)

noncomputable def mix (s : Finset ℕ) (f : ℕ → ℂ) (A : R) : R :=
  ∑ i ∈ s, C (f i) * homogeneousComponent i A

lemma remove (q : ℂ) (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (f : ℕ → ℂ) (A : R) :
    mix s (fun i => f i * (q ^ i - q ^ a)) A =
      dil q (mix (insert a s) f A) - C (q ^ a) * mix (insert a s) f A := by
  have hc (z : ℂ) : dil q (C z) = C z := by rw [dil, aeval_C, algebraMap_eq]
  unfold mix
  rw [Finset.sum_insert ha, map_add, mul_add, add_sub_add_comm, map_mul, hc, scale]
  have e : C (f a) * (C (q ^ a) * homogeneousComponent a A) =
      C (q ^ a) * (C (f a) * homogeneousComponent a A) := by ring
  rw [e, sub_self, zero_add, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_sub, map_mul, hc, scale]
  ring

lemma extract (q : ℂ) (hq : q ≠ 0) (hi : Function.Injective (fun i : ℕ => q ^ i))
    (P Q : R) (hQ : Q ≠ 0) (h : dil q P * Q = P * dil q Q)
    (d : ℕ) (s : Finset ℕ) (hd : d ∈ s) (f : ℕ → ℂ) (hf : f d ≠ 0)
    (he : P * mix s f Q = Q * mix s f P) :
    P * homogeneousComponent d Q = Q * homogeneousComponent d P := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s = {d}
    · subst s
      simp only [mix, Finset.sum_singleton] at he
      apply mul_left_cancel₀ (show (C (f d) : R) ≠ 0 from (map_ne_zero_iff _ (C_injective _ _)).mpr hf)
      linear_combination he
    obtain ⟨a, ha, had⟩ : ∃ a ∈ s, a ≠ d := by
      by_contra! hn
      exact hs (Finset.ext fun i => by
        rw [Finset.mem_singleton]
        exact ⟨hn i, fun e => e.symm ▸ hd⟩)
    apply ih (s.erase a) (Finset.erase_ssubset ha) (Finset.mem_erase.mpr ⟨Ne.symm had, hd⟩)
      (fun i => f i * (q ^ i - q ^ a)) (mul_ne_zero hf (sub_ne_zero.mpr (hi.ne (Ne.symm had))))
    rw [remove q _ a (Finset.notMem_erase _ _), remove q _ a (Finset.notMem_erase _ _),
      Finset.insert_erase ha]
    have ht := congrArg (dil q) he
    rw [map_mul, map_mul] at ht
    apply mul_left_cancel₀ (show dil q Q ≠ 0 from (map_ne_zero_iff _ (inj q hq)).mpr hQ)
    linear_combination Q * ht - dil q (mix s f Q) * h - dil q Q * C (q ^ a) * he

lemma full (A : R) (n : ℕ) (hn : A.totalDegree < n) :
    mix (Finset.range n) (fun _ => 1) A = A := by
  simp only [mix, map_one, one_mul]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono hn) ?_).symm (sum_homogeneousComponent A)
  intro i _ hi
  exact homogeneousComponent_eq_zero i A (by simp at hi; omega)

end OMA.Aux_mo_239538

open OMA.Aux_mo_239538 in
theorem OMA.solution : type_of% @OMA.S_mo_239538.main := by
  intro q hq hr P Q hQ h
  have hi : Function.Injective (fun i : ℕ => q ^ i) := by
    intro i j e
    change q ^ i = q ^ j at e
    wlog hij : i ≤ j generalizing i j
    · exact (this e.symm (by omega)).symm
    by_contra hn
    apply hr (j - i) (by omega)
    apply mul_right_cancel₀ (pow_ne_zero i hq)
    rw [← pow_add, Nat.sub_add_cancel hij, one_mul, e]
  let n := max P.totalDegree Q.totalDegree + 1
  have hp := full P n (by unfold n; omega)
  have ht := full Q n (by unfold n; omega)
  obtain ⟨d, hd, hz⟩ : ∃ d ∈ Finset.range n, homogeneousComponent d Q ≠ 0 := by
    by_contra! hn
    apply hQ
    exact ht.symm.trans (Finset.sum_eq_zero fun i hi' => by rw [hn i hi', mul_zero])
  exact ⟨d, _, _, homogeneousComponent_isHomogeneous d P, homogeneousComponent_isHomogeneous d Q,
    hz, extract q hq hi P Q hQ h d _ hd (fun _ => 1) one_ne_zero (by rw [ht, hp, mul_comm])⟩
