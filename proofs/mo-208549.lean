import OMAStatements.S_mo_208549
import Mathlib

-- Problem: mo-208549
-- Upstream: https://mathoverflow.net/questions/208549
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_208549

theorem ultra {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (h : ∀ x y, v (x + y) ≤ max (v x) (v y)) (x y z : L) :
    v (x - z) ≤ max (v (x - y)) (v (z - y)) := by
  rw [v.map_sub z y]
  simpa only [sub_add_sub_cancel] using h (x - y) (y - z)

theorem quad (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q)
    (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (α : ℝ) (c : ℚ),
      α ^ 2 = (c : ℝ) ∧ (∀ r : ℚ, (r : ℝ) ≠ α) ∧ |(-α) - α| < ε ∧
      ∀ q ∈ S, ∃ a b : ℤ,
        b ≠ 0 ∧ (4 * c : ℚ) = (a : ℚ) / (b : ℚ) ∧
        (q : ℤ) ^ (2 * N) ∣ a ∧ ¬ ((q : ℤ) ∣ b) := by
  let P := ∏ q ∈ S, q
  have hP : 0 < P := Finset.prod_pos fun q hq => (hp q hq).pos
  let m := P ^ N
  have hm : 0 < m := pow_pos hP _
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.sqrt 2 * m / ε)
  let d := P * k + 1
  have hd : 0 < d := Nat.succ_pos _
  have hdk : k ≤ d := Nat.le_trans (Nat.le_mul_of_pos_left k hP) (Nat.le_succ _)
  have hi := (irrational_sqrt_two.mul_natCast hm.ne').div_natCast hd.ne'
  refine ⟨Real.sqrt 2 * m / d, 2 * (m : ℚ)^2 / (d : ℚ)^2, ?_,
    fun r => (hi.ne_rat r).symm, ?_, ?_⟩
  · push_cast
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have hb := (div_lt_iff₀ he).mp (hk.trans_le (Nat.cast_le.mpr hdk))
    rw [show -(Real.sqrt 2 * m / d) - Real.sqrt 2 * m / d =
      -(2 * Real.sqrt 2 * m / d) by ring, abs_neg, abs_of_nonneg (by positivity)]
    exact (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm ε])
  · intro q hq
    have hqP : q ∣ P := Finset.dvd_prod_of_mem id hq
    refine ⟨8 * (m : ℤ)^2, (d : ℤ)^2, by positivity, ?_, ?_, ?_⟩
    · push_cast
      ring
    · rw [mul_comm 2 N, pow_mul]
      have hqm : q ^ N ∣ m := pow_dvd_pow_of_dvd hqP _
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by exact_mod_cast hqm) _) _
    · have hnd : ¬ q ∣ d := fun h =>
        (hp q hq).not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hqP k)).mpr h)
      have hn : ¬ q ∣ d ^ 2 := fun h => hnd ((hp q hq).dvd_of_dvd_pow h)
      exact_mod_cast hn

end OMA.Aux_mo_208549

open OMA.Aux_mo_208549

theorem OMA.solution : type_of% @OMA.S_mo_208549.main := by
  classical
  refine ⟨?_, ?_, ?_, quad⟩
  · intro K L _ _ _ _ _ _ n p
    let d := Module.finrank K L
    have hd : 0 < d := Module.finrank_pos
    have hc : Fintype.card (L ≃ₐ[K] L) = d := by
      simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K L
    let q := fun j => Algebra.trace K L (p j) / (d : K)
    have hav (j : Fin n) :
        (algebraMap K L (q j) - p j) * (d : L) =
          ∑ σ : L ≃ₐ[K] L, (σ (p j) - p j) := by
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
      dsimp only [q]
      rw [map_div₀, map_natCast, trace_eq_sum_automorphisms, sub_mul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne' : (d : L) ≠ 0), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, hc, nsmul_eq_mul, mul_comm (d : L)]
    refine ⟨q, ?_, ?_, ?_⟩
    · intro v ε hv h j
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by positivity)
      rw [v.map_sub, ← show v (d : L) = (d : ℝ) from hv, ← v.map_mul, hav]
      refine (v.sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _σ : L ≃ₐ[K] L, ε := Finset.sum_le_sum fun σ _ => h σ j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, hv, mul_comm]
    · intro v hu hv
      have bound (j : Fin n) (ε : ℝ) (he : 0 ≤ ε)
          (h : ∀ σ : L ≃ₐ[K] L, v (σ (p j) - p j) ≤ ε) :
          v (p j - algebraMap K L (q j)) ≤ ε := by
        rw [v.map_sub, ← mul_one (v _), ← hv, ← v.map_mul, hav]
        suffices ∀ s : Finset (L ≃ₐ[K] L), v (∑ σ ∈ s, (σ (p j) - p j)) ≤ ε from
          this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using he
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hu _ _).trans (max_le (h a) ih)
      refine ⟨fun ε he h j => bound j ε he fun σ => h σ j, ?_⟩
      intro hi r j
      apply bound j _ (v.nonneg _)
      intro σ
      have e := hi σ (p j - algebraMap K L (r j))
      rw [map_sub, σ.commutes] at e
      exact (ultra v hu _ (algebraMap K L (r j)) _).trans (max_le e.le le_rfl)
    · intro v r ε hi hr
      have h (σ : L ≃ₐ[K] L) (j : Fin n) : v (σ (p j) - algebraMap K L (r j)) ≤ ε := by
        simpa only [map_sub, σ.commutes] using (hi σ (p j - algebraMap K L (r j))).le.trans (hr j)
      constructor
      · intro σ j
        rw [two_mul]
        apply (v.sub_le _ (algebraMap K L (r j)) _).trans
        rw [v.map_sub (algebraMap K L (r j))]
        exact add_le_add (h σ j) (hr j)
      · intro hu σ j
        exact (ultra v hu _ (algebraMap K L (r j)) _).trans (max_le (h σ j) (hr j))
  · intro K L _ _ _ _ _ v hu hi x y h
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K ({y} : Set L)),
      IntermediateField.mem_fixedField_iff]
    intro σ hs
    have hy := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hs y
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton y))
    have e := hi σ (x - y)
    rw [map_sub, hy] at e
    by_contra hn
    apply (h σ hn).not_ge
    rw [v.map_sub y x]
    exact (ultra v hu _ y _).trans (max_le e.le le_rfl)
  · intro K L _ _ _ _ _ v x
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · intro h ε he σ
      simpa [h σ] using he
    · intro h σ
      by_contra hn
      exact lt_irrefl _ (h _ (v.pos (sub_ne_zero.mpr hn)) σ)
