import OMAStatements.S_mo_479462
import Mathlib
open NumberField Ideal Module NumberField.InfinitePlace
open scoped nonZeroDivisors Real
-- ID: mo-479462
-- UTC: 2026-12-21T04:32:35Z
-- SHA: 8b016ec84c73f2ff365beddaab3a05fd4b1cb8f5
-- Model: GPT-6

open OMA.S_mo_479462
theorem OMA.solution : type_of% @OMA.S_mo_479462.main := by
  classical
  intro p hp h4 K _ _ hk hx
  obtain ⟨x,hx⟩ := hx
  have hr := (NumberField.RingOfIntegers.rank K).trans hk
  let B := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr hr)
  let q := p / 4 + 1
  have hq : p + 1 = 4*q := by unfold q; omega
  let y := (1+x)/2
  have hy : y^2 - y + (q:K) = 0 := by
    have h : (p:K) + 1 = 4*q := by exact_mod_cast hq
    unfold y
    linear_combination hx / 4 - h / 4
  have hi : IsIntegral ℤ y := by
    refine ⟨Polynomial.X^2 - Polynomial.X + Polynomial.C (q:ℤ), ?_, ?_⟩
    · monicity!
    · simpa using hy
  let z : 𝓞 K := ⟨y,hi⟩
  have hz : z^2 - z + (q : 𝓞 K) = 0 := by
    apply (IsFractionRing.injective (𝓞 K) K)
    rw [map_add,map_sub,map_pow,map_natCast,map_zero]
    exact hy
  let A := Algebra.leftMulMatrix B z
  have ha : A^2 - A + (q:Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
    simpa [A] using congrArg (Algebra.leftMulMatrix B) hz
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) ha
  have f := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) ha
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply] at e f
  have hne : A 0 1 ≠ 0 := by
    intro he
    rw [he] at e
    have : 0 < (q:ℤ) := by unfold q; positivity
    nlinarith [sq_nonneg (2*A 0 0-1)]
  have ht : Algebra.trace ℤ (𝓞 K) z = 1 := by
    rw [Algebra.trace_eq_matrix_trace B]
    change A.trace = 1
    rw [Matrix.trace_fin_two]
    apply mul_left_cancel₀ hne
    linarith
  have ht1 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by rw [Algebra.trace_eq_matrix_trace B,map_one]; simp
  have ht2 : Algebra.trace ℤ (𝓞 K) (z*z) = 1 - 2*q := by
    have hh : z*z = z - q • (1 : 𝓞 K) := by
      rw [nsmul_eq_mul, mul_one, ← pow_two]
      linear_combination hz
    rw [hh,map_sub,map_nsmul,ht,ht1,nsmul_eq_mul,mul_comm]
  let v : Fin 2 → 𝓞 K := ![1,z]
  have hd := Algebra.discr_of_matrix_vecMul (A := ℤ) B (B.toMatrix v)
  rw [B.toMatrix_map_vecMul, NumberField.discr_eq_discr K B] at hd
  have hdv : Algebra.discr ℤ v = -(p:ℤ) := by
    simp [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply,v,ht,ht1,ht2]
    omega
  have hbound : |NumberField.discr K| ≤ (p:ℤ) := by
    have hdvd : NumberField.discr K ∣ -(p:ℤ) := ⟨_,hdv.symm.trans (hd.trans (mul_comm _ _))⟩
    have dd : |NumberField.discr K| ∣ (p:ℤ) := by
      rw [abs_eq_max_neg]; cases max_choice (NumberField.discr K) (-NumberField.discr K) with
      | inl h => rw [h]; simpa using hdvd
      | inr h => rw [h]; simpa using hdvd
    exact Int.le_of_dvd (by exact_mod_cast hp.pos) dd
  have small (C : ClassGroup (𝓞 K)) : ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      absNorm (I : Ideal (𝓞 K)) ^ 2 < p := by
    obtain ⟨I,hI,h⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    refine ⟨I,hI,?_⟩
    rw [hk] at h
    have hc := card_add_two_mul_card_eq_rank K
    have hl : (4 / Real.pi) ^ nrComplexPlaces K ≤ 3/2 := by
      have hh : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by omega
      rcases hh with hh|hh
      · norm_num [hh]
      rw [hh,pow_one,div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hb : |(NumberField.discr K:ℝ)| ≤ p := by exact_mod_cast hbound
    have hs := Real.sqrt_le_sqrt hb
    have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hu := mul_le_mul hl hs (Real.sqrt_nonneg _) (by norm_num)
    norm_num [Nat.factorial] at h
    have hu' : (absNorm (I : Ideal (𝓞 K)):ℝ) < Real.sqrt p := by
      nlinarith [Real.sqrt_pos.mpr hpos]
    have := pow_lt_pow_left₀ hu' (by positivity) (show 2 ≠ 0 by decide)
    rw [Real.sq_sqrt hpos.le] at this
    exact_mod_cast this
  choose I hI hi using small
  let N := Nat.sqrt (p-1)
  have code (C : ClassGroup (𝓞 K)) :
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ c < a ∧ a*b ≤ N ∧
        ∀ i j : ℤ, i • B 0 + j • B 1 ∈ (I C : Ideal (𝓞 K)) ↔
          j % b = 0 ∧ (i + j / b * c) % a = 0 := by
    let J : Ideal (𝓞 K) := I C
    let Q := 𝓞 K ⧸ J
    have hc : Nat.card Q = absNorm J := by rw [absNorm_apply, Submodule.cardQuot_apply]
    have hn : 0 < Nat.card Q := hc.symm ▸ Nat.pos_of_ne_zero (absNorm_ne_zero_of_nonZeroDivisors (I C))
    letI : Finite Q := (Nat.card_pos_iff.mp hn).2
    let u : Q := Ideal.Quotient.mk J (B 0)
    let w : Q := Ideal.Quotient.mk J (B 1)
    let a := addOrderOf u
    have ha : 0 < a := addOrderOf_pos u
    have hu (i : ℤ) : i • u = 0 ↔ i % a = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.symm
    have ex : ∃ n : ℕ, 0 < n ∧ ∃ k : ℤ, (n:ℤ) • w = k • u :=
      ⟨addOrderOf w, addOrderOf_pos w, 0, by rw [zero_smul, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
    let b := Nat.find ex
    obtain ⟨hb,k,hk⟩ := Nat.find_spec ex
    change 0 < b at hb
    change (b:ℤ) • w = k • u at hk
    let c := (k % a).toNat
    have hca : (c:ℤ) = k % a := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hcl : c < a := by have := Int.emod_lt_of_pos k (show (0:ℤ) < a by omega); omega
    have hbc : (b:ℤ) • w = (c:ℤ) • u := by
      rw [hk, ← sub_eq_zero, ← sub_smul, hu, hca]
      simp [Int.sub_emod]
    have rel (i j : ℤ) : i • u + j • w = 0 ↔
        j % b = 0 ∧ (i + j / b * c) % a = 0 := by
      have hh : i • u + j • w = (i + j / b * c) • u + (j % b) • w := by
        rw [add_smul, mul_smul, ← hbc, ← mul_smul, add_assoc, ← add_smul,
          mul_comm (j / b), add_comm ((b:ℤ) * _), Int.emod_add_mul_ediv]
      rw [hh]
      constructor
      · intro he
        have h0 : 0 ≤ j % b := Int.emod_nonneg _ (by omega)
        have h1 := Int.emod_lt_of_pos j (show (0:ℤ) < b by omega)
        have he0 : j % b = 0 := by
          by_contra hn
          refine Nat.find_min ex (m := (j % b).toNat) (show (j % b).toNat < b by omega)
            ⟨by omega, -(i + j / b * c), ?_⟩
          rw [Int.toNat_of_nonneg h0, neg_smul]
          exact eq_neg_of_add_eq_zero_right he
        rw [he0, zero_smul, add_zero] at he
        exact ⟨he0,(hu _).mp he⟩
      · rintro ⟨hj,hi⟩
        rw [hj,zero_smul,add_zero]
        exact (hu _).mpr hi
    refine ⟨a,b,c,ha,hb,hcl,?_,?_⟩
    · let g : Fin a × Fin b → Q := fun t => (t.1.val:ℤ) • u + (t.2.val:ℤ) • w
      have hg : Function.Injective g := by
        rintro ⟨i,j⟩ ⟨r,s⟩ he
        change (i.val:ℤ) • u + (j.val:ℤ) • w = (r.val:ℤ) • u + (s.val:ℤ) • w at he
        have he' : ((i.val:ℤ)-r.val) • u + ((j.val:ℤ)-s.val) • w = 0 := by
          rw [sub_smul,sub_smul]
          exact sub_add_sub_comm _ _ _ _ |>.trans (sub_eq_zero.mpr he)
        obtain ⟨hj,hi⟩ := (rel _ _).mp he'
        have aux (n : ℕ) (l m : Fin n) (h : ((l.val:ℤ)-m.val) % n = 0) : l = m := by
          have hd := Int.dvd_of_emod_eq_zero h
          have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
          ext; omega
        have js := aux b j s hj
        subst s
        simp only [sub_self,Int.zero_ediv,zero_mul,add_zero] at hi
        rw [aux a i r hi]
      have h := Nat.card_le_card_of_injective g hg
      rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,hc] at h
      exact h.trans (Nat.le_sqrt.mpr (Nat.le_sub_one_of_lt (by simpa [pow_two,J] using hi C)))
    · intro i j
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_add,map_zsmul,map_zsmul]
      exact rel i j
  choose a b c ha hb hc hn hm using code
  let g : ClassGroup (𝓞 K) → Fin N × Fin N := fun C =>
    (⟨a C - 1, by have hh := (Nat.le_mul_of_pos_right (a C) (hb C)).trans (hn C); have := ha C; omega⟩,
     ⟨a C * (b C - 1) + c C, by
       have h : b C - 1 + 1 = b C := Nat.sub_add_cancel (hb C)
       have := congrArg (a C * ·) h
       rw [Nat.mul_add,Nat.mul_one] at this
       have := hn C
       have := hc C
       omega⟩)
  have hg : Function.Injective g := by
    intro C D he
    have hu := congrArg (fun t : Fin N × Fin N => t.1.val) he
    have hv := congrArg (fun t : Fin N × Fin N => t.2.val) he
    simp only [g] at hu hv
    have ea : a C = a D := by have := ha C; have := ha D; omega
    rw [ea] at hv
    have hcc := hc C
    rw [ea] at hcc
    have hcd := hc D
    have eb : b C = b D := by
      have := hb C
      have := hb D
      rcases lt_trichotomy (b C) (b D) with h|h|h
      · have hh := Nat.mul_le_mul_left (a D) (show b C - 1 + 1 ≤ b D - 1 by omega)
        rw [Nat.mul_add,Nat.mul_one] at hh
        omega
      · exact h
      · have hh := Nat.mul_le_mul_left (a D) (show b D - 1 + 1 ≤ b C - 1 by omega)
        rw [Nat.mul_add,Nat.mul_one] at hh
        omega
    rw [eb] at hv
    have ec : c C = c D := Nat.add_left_cancel hv
    have eq : I C = I D := by
      apply Subtype.ext
      ext t
      have ht := B.sum_repr t
      rw [Fin.sum_univ_two] at ht
      rw [← ht,hm C,hm D,ea,eb,ec]
    exact (hI C).symm.trans ((congrArg ClassGroup.mk0 eq).trans (hI D))
  have h := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card] at h
  change NumberField.classNumber K ≤ N * N at h
  intro hd
  have hh := Nat.le_of_dvd (NumberField.classNumber_pos K) hd
  have hN : N * N ≤ p - 1 := Nat.sqrt_le _
  omega
