import OMAStatements.S_mo_264738
import Mathlib

-- Problem: mo-264738
-- Upstream: https://mathoverflow.net/questions/264738
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_264738

open Function Polynomial Polynomial.Gal Ideal

variable (R : Type*) [CommRing R] (a b : ℕ)

noncomputable def Φ : R[X] :=
  X ^ 5 - C (a : R) * X + C (b : R)

variable {R}

theorem map_Phi {S : Type*} [CommRing S] (f : R →+* S) : (Φ R a b).map f = Φ S a b := by simp [Φ]

theorem coeff_zero_Phi : (Φ R a b).coeff 0 = (b : R) := by simp [Φ, coeff_X_pow]

theorem coeff_five_Phi : (Φ R a b).coeff 5 = 1 := by
  simp [Φ, -map_natCast]

variable [Nontrivial R]

theorem degree_Phi : (Φ R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [Φ, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

theorem natDegree_Phi : (Φ R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (degree_Phi a b)

theorem leadingCoeff_Phi : (Φ R a b).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_Phi, coeff_five_Phi]

theorem monic_Phi : (Φ R a b).Monic :=
  leadingCoeff_Phi a b

theorem irreducible_Phi (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) :
    Irreducible (Φ ℚ a b) := by
  rw [← map_Phi a b (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion
    · rwa [span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero), Int.prime_iff_natAbs_prime]
    · rw [leadingCoeff_Phi, mem_span_singleton]
      exact mod_cast mt Nat.dvd_one.mp hp.ne_one
    · intro n hn
      rw [mem_span_singleton]
      rw [degree_Phi] at hn; norm_cast at hn
      interval_cases n <;>
      simp +decide only [Φ, coeff_X_pow, coeff_C, Int.natCast_dvd_natCast.mpr,
        hpb, if_true, coeff_C_mul, if_false, coeff_X_zero, hpa, coeff_add, zero_add, mul_zero,
        coeff_sub, add_zero, zero_sub, dvd_neg, neg_zero, dvd_mul_of_dvd_left]
    · simp only [degree_Phi, ← WithBot.coe_zero]
      decide
    · rw [coeff_zero_Phi, span_singleton_pow, mem_span_singleton]
      exact mt Int.natCast_dvd_natCast.mp hp2b
  all_goals exact Monic.isPrimitive (monic_Phi a b)

theorem real_roots_Phi_le : Fintype.card ((Φ ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← map_Phi a b (algebraMap ℤ ℚ), Φ, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc, map_ofNat] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

theorem real_roots_Phi_ge_aux (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (Φ ℚ a b) = 0 ∧ aeval y (Φ ℚ a b) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (Φ ℚ a b)
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, Φ]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (Φ ℚ a b).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

theorem real_roots_Phi_ge (hab : b < a) : 2 ≤ Fintype.card ((Φ ℚ a b).rootSet ℝ) := by
  have q_ne_zero : Φ ℚ a b ≠ 0 := (monic_Phi a b).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := real_roots_Phi_ge_aux a b hab
  have key : ↑({x, y} : Finset ℝ) ⊆ (Φ ℚ a b).rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots_Phi (h : (Φ ℚ a b).Separable) : Fintype.card ((Φ ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (natDegree_Phi a b)

theorem not_solvable_by_rad (p : ℕ) (x : ℂ) (hx : aeval x (Φ ℚ a b) = 0) (hab : b < a)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) : x ∉ solvableByRad ℚ ℂ := by
  have := Polynomial.Gal.splits_ℚ_ℂ (p := Φ ℚ a b)
  have h_irred := irreducible_Phi a b p hp hpa hpb hp2b
  have hbij : Bijective (galActionHom (Φ ℚ a b) ℂ) := by
    apply galActionHom_bijective_of_prime_degree' h_irred
    · simp only [natDegree_Phi]; decide
    · rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
      exact (real_roots_Phi_le a b).trans (Nat.le_succ 3)
    · simp_rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
      exact real_roots_Phi_ge a b hab
  apply mt (isSolvable_gal_of_irreducible · h_irred hx)
  intro h
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_)
    (Group.isSolvable_of_surjective hbij.2)
  rw_mod_cast [Cardinal.mk_fintype, complex_roots_Phi a b h_irred.separable]

/-- every real root of the quintic is not solvable by radicals -/
theorem key (y : ℝ) (hy : y ^ 5 - 81 * y + 33 = 0) : ((y : ℝ) : ℂ) ∉ solvableByRad ℚ ℂ := by
  apply not_solvable_by_rad 81 33 3 <;> try decide
  simp only [Φ, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  have : ((y : ℂ)) ^ 5 - 81 * (y : ℂ) + 33 = 0 := by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hy
  simpa using this

def matA : Matrix (Fin 3) (Fin 3) ℚ := !![2, 44, 113; 1, 0, 0; 2, 3, 0]
def vecB : Fin 3 → ℚ := ![-7, -1, 1]
def vecC : Fin 3 → ℚ := ![113, 1, 1]

theorem exists_root : ∃ y : ℝ, 0 < y ∧ y < 1 / 2 ∧ y ^ 5 - 81 * y + 33 = 0 := by
  have hc : ContinuousOn (fun y : ℝ => y ^ 5 - 81 * y + 33) (Set.Icc 0 (1 / 2)) := by fun_prop
  obtain ⟨y, hy, h0⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  exact ⟨y, hy.1, hy.2, h0⟩

theorem ident (z q : ℝ) (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) (hq : q ≠ 0)
    (hqd : q = 2 * z ^ 2 + 3 * z - 3) :
    2 * (z + 1) + 44 * (-1 / z) + 113 * (-z / q) + -7 + 113 / (z + 1)
      = 4 * (z ^ 5 - 81 * z + 33) / (z * (z + 1) * q) := by
  field_simp
  rw [hqd]
  ring

end OMA.Aux_mo_264738

open OMA.Aux_mo_264738 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264738.main) := by
  intro h
  obtain ⟨y, hy0, hy1, hy⟩ := exists_root
  have hq : 2 * y ^ 2 + 3 * y - 3 < 0 := by nlinarith
  have hA : ∀ i j, 0 ≤ matA i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [matA]
  have hc : ∀ i, 0 < vecC i := by
    intro i
    fin_cases i <;> simp [vecC]
  have hdet : matA.det ≠ 0 := by
    simp [matA, Matrix.det_fin_three]
  have hex : ∃ x : Fin 3 → ℝ, (∀ i, x i ≠ 0) ∧
      ∀ i, ∑ j, (matA i j : ℝ) * x j + (vecB i : ℝ) + (vecC i : ℝ) / x i = 0 := by
    have h1 : y + 1 ≠ 0 := by positivity
    have h2 : y ≠ 0 := hy0.ne'
    have h3 : 2 * y ^ 2 + 3 * y - 3 ≠ 0 := hq.ne
    refine ⟨![y + 1, -1 / y, -y / (2 * y ^ 2 + 3 * y - 3)], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [h1, h2, h3]
    · intro i
      fin_cases i
      · have E0 := ident y _ h2 h1 h3 rfl
        rw [hy] at E0
        simp [matA, vecB, vecC, Fin.sum_univ_three]
        linear_combination E0
      · simp [matA, vecB, vecC, Fin.sum_univ_three]
        field_simp
        ring
      · simp [matA, vecB, vecC, Fin.sum_univ_three]
        field_simp
        ring
  obtain ⟨x, hx0, hx, hrad⟩ := h 3 matA vecB vecC hA hc hdet hex
  have e1 := hx 1
  have e2 := hx 2
  have e0 := hx 0
  simp [matA, vecB, vecC, Fin.sum_univ_three] at e0 e1 e2
  have x0 := hx0 0
  have x1 := hx0 1
  have x2 := hx0 2
  obtain ⟨z, hz⟩ : ∃ z, z = x 0 - 1 := ⟨_, rfl⟩
  have hx0z : x 0 = z + 1 := by rw [hz]; ring
  rw [hx0z] at e0 e1 e2 x0
  have hx1 : x 1 * z = -1 := by
    field_simp at e1
    linear_combination e1
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hx1
  have hx1' : x 1 = -1 / z := by
    field_simp
    linear_combination hx1
  rw [hx1'] at e0 e2
  have hx2 : x 2 * (2 * z ^ 2 + 3 * z - 3) = -z := by
    field_simp at e2
    linear_combination e2
  have hq0 : 2 * z ^ 2 + 3 * z - 3 ≠ 0 := by
    intro h0
    rw [h0] at hx2
    simp at hx2
    exact hz0 hx2
  have hx2' : x 2 = -z / (2 * z ^ 2 + 3 * z - 3) := by
    rw [eq_div_iff hq0]; exact hx2
  rw [hx2'] at e0
  have hzz : z ^ 5 - 81 * z + 33 = 0 := by
    have h4 := ident z _ hz0 x0 hq0 rfl
    rw [e0] at h4
    have := (div_eq_zero_iff.mp h4.symm).resolve_right (mul_ne_zero (mul_ne_zero hz0 x0) hq0)
    linarith
  have hmem : ((z : ℝ) : ℂ) ∈ solvableByRad ℚ ℂ := by
    have := sub_mem (hrad 0) (one_mem (solvableByRad ℚ ℂ))
    rw [hz]
    simpa using this
  exact key _ hzz hmem
