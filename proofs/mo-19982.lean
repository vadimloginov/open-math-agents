import OMAStatements.S_mo_19982
import Mathlib

-- Problem: mo-19982
-- Upstream: https://mathoverflow.net/questions/19982
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_19982
open Finset MvPolynomial Matrix

lemma bounds {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    M.det.natAbs ≤ ∑ σ : Equiv.Perm ι, ∏ i, (M (σ i) i).natAbs ∧
    (∑ σ : Equiv.Perm ι, ∏ i, (M (σ i) i).natAbs) ≤ ∏ i, ∑ j, (M j i).natAbs := by
  classical
  constructor
  · rw [det_apply]
    apply (Int.natAbs_sum_le _ _).trans
    apply sum_le_sum
    intro σ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h] <;> exact le_of_eq (map_prod Int.natAbsHom (fun i => M (σ i) i) univ)
  · rw [Fintype.prod_sum (fun i j => (M j i).natAbs)]
    let e : Equiv.Perm ι → ι → ι := fun σ => σ
    have he : Function.Injective e := fun _ _ h => Equiv.ext (congrFun h)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show univ.image e ⊆ univ from subset_univ _) (fun _ _ _ => Nat.zero_le _))
    rw [sum_image he.injOn]

abbrev E := Fin 3 →₀ ℕ
abbrev P := MvPolynomial (Fin 3) ℤ
def deg (m : E) := m 0 + m 1 + m 2
def mons (D : ℕ) : Finset E := univ.finsuppAntidiag D
lemma mem {m : E} {D : ℕ} : m ∈ mons D ↔ deg m = D := by
  simp [mons, mem_finsuppAntidiag, Fin.sum_univ_succ, deg, add_assoc]

noncomputable def colP (F : P) (v : Fin 3) (s : E) := monomial s (1 : ℤ) * pderiv v F

lemma info {F : P} {d : ℕ} (hf : ∀ m ∈ F.support, deg m = d)
    (v : Fin 3) (s m : E) (hm : coeff m (colP F v s) ≠ 0) :
    s ≤ m ∧ m - s + Finsupp.single v 1 ∈ F.support ∧
    deg m + 1 = deg s + d ∧
    (coeff m (colP F v s)).natAbs ≤ d * (coeff (m - s + Finsupp.single v 1) F).natAbs := by
  unfold colP at *
  rw [coeff_monomial_mul'] at hm ⊢
  split at hm
  next h =>
    rw [if_pos h, one_mul, coeff_pderiv]
    rw [one_mul, coeff_pderiv] at hm
    have ht := mem_support_iff.mpr (left_ne_zero_of_mul hm)
    refine ⟨h, ht, ?_, ?_⟩
    · have a := hf _ ht
      have b := h 0
      have c := h 1
      have e := h 2
      fin_cases v <;> simp [deg] at a ⊢ <;> omega
    · rw [Int.natAbs_mul, mul_comm]
      apply Nat.mul_le_mul_right
      have a := hf _ ht
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, Int.natAbs_natCast]
      fin_cases v <;> simp [deg] at a ⊢ <;> omega
  next => contradiction

lemma normCol {F : P} {d : ℕ} (hf : ∀ m ∈ F.support, deg m = d)
    (v : Fin 3) (s : E) (D : ℕ) :
    (∑ i : ↥(mons D), (coeff i.val (colP F v s)).natAbs) ≤
    d * ∑ m ∈ F.support, (coeff m F).natAbs := by
  classical
  let t := univ.filter (fun i : ↥(mons D) => coeff i.val (colP F v s) ≠ 0)
  let e := fun i : ↥(mons D) => i.val - s + Finsupp.single v 1
  have H (i) (hi : i ∈ t) := info hf v s i.val (mem_filter.mp hi).2
  have hin : Set.InjOn e ↑t := by
    intro i hi j hj hij
    have a : i.val - s = j.val - s := add_right_cancel hij
    exact Subtype.ext (by rw [← tsub_add_cancel_of_le (H i hi).1, a,
      tsub_add_cancel_of_le (H j hj).1])
  have sub : t.image e ⊆ F.support := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact (H i hi).2.1
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  rw [sum_image hin]
  apply le_trans (le_of_eq (sum_subset (show t ⊆ univ from subset_univ _) ?_).symm)
  · exact sum_le_sum fun i hi => (H i hi).2.2.2
  · intro i _ hi
    simp [t] at hi
    simp [hi]

noncomputable def coeffVec (D : ℕ) (g : MvPolynomial (Fin 3) ℚ) : ↥(mons D) → ℚ :=
  fun i => coeff i.val g

def cols (D : ℕ) (F : P) : Set (↥(mons D) → ℚ) :=
  {y | ∃ v s, (colP F v s).support ⊆ mons D ∧
    y = fun i => ((coeff i.val (colP F v s) : ℤ) : ℚ)}

lemma plus (D : ℕ) (a b : MvPolynomial (Fin 3) ℚ) :
    coeffVec D (a+b) = coeffVec D a + coeffVec D b := by ext; simp [coeffVec]

lemma inSpan {F : P} {d : ℕ} (hf : ∀ m ∈ F.support, deg m = d)
    (D : ℕ) (v : Fin 3) (A : MvPolynomial (Fin 3) ℚ) :
    coeffVec D (A * (pderiv v F).map (Int.castRingHom ℚ)) ∈ Submodule.span ℚ (cols D F) := by
  classical
  induction A using MvPolynomial.induction_on' with
  | add a b ha hb => rw [add_mul, plus]; exact Submodule.add_mem _ ha hb
  | monomial s a =>
    have eq : coeffVec D (monomial s a * (pderiv v F).map (Int.castRingHom ℚ)) =
        a • (fun i : ↥(mons D) => ((coeff i.val (colP F v s) : ℤ) : ℚ)) := by
      funext i
      simp [coeffVec, colP, coeff_monomial_mul', coeff_map, mul_ite]
    rw [eq]
    apply Submodule.smul_mem
    by_cases h : D + 1 = deg s + d
    · refine Submodule.subset_span ⟨v,s,?_,rfl⟩
      intro m hm
      exact mem.mpr (Nat.add_right_cancel ((info hf v s m
        (mem_support_iff.mp hm)).2.2.1.trans h.symm))
    · convert Submodule.zero_mem (Submodule.span ℚ (cols D F)) using 1
      funext i
      have hz : coeff i.val (colP F v s) = 0 := by
        by_contra hn
        exact h (by rw [← mem.mp i.property]; exact (info hf v s i.val hn).2.2.1)
      simp [hz]

lemma select {ι : Type} [Fintype ι] (S : Set (ι → ℚ))
    (h : ∀ i, Pi.basisFun ℚ ι i ∈ Submodule.span ℚ S) :
    ∃ b : ι → ι → ℚ, LinearIndependent ℚ b ∧ ∀ i, b i ∈ S := by
  classical
  obtain ⟨t, ht, he, hl⟩ := exists_linearIndependent ℚ S
  have hh : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : t → ι → ℚ)) := by
    rw [Subtype.range_coe, he, ← (Pi.basisFun ℚ ι).span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  let e := (Pi.basisFun ℚ ι).indexEquiv (Module.Basis.mk hl hh)
  exact ⟨_, hl.comp e e.injective, fun i => ht (e i).property⟩

lemma primeBound {p : ℕ} {z : ℤ} (hz : z ≠ 0) (hd : (p : ℤ) ∣ z) :
    p ≤ z.natAbs := by
  have h := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at h
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h

lemma vanish {D : ℕ} {F : P} {v : Fin 3} {s : E}
    (hs : (colP F v s).support ⊆ mons D)
    {K : Type} [Field K] (x : Fin 3 → K)
    (hx : eval x ((pderiv v F).map (Int.castRingHom K)) = 0) :
    (∑ i : ↥(mons D), (∏ j ∈ i.val.support, x j ^ i.val j) *
      ((coeff i.val (colP F v s) : ℤ) : K)) = 0 := by
  let g := colP F v s
  have h : eval x (g.map (Int.castRingHom K)) = 0 := by
    simp [g, colP, hx]
  have sub : (g.map (Int.castRingHom K)).support ⊆ mons D :=
    (support_map_subset _ _).trans hs
  rw [eval_eq, sum_subset sub] at h
  · rw [sum_coe_sort (mons D) (fun m => (∏ j ∈ m.support, x j ^ m j) *
        ((coeff m g : ℤ) : K))]
    simpa [coeff_map, mul_comm] using h
  · intro m _ hm
    rw [notMem_support_iff.mp hm, zero_mul]

end OMA.Aux_mo_19982

open OMA.Aux_mo_19982 MvPolynomial Finset Matrix

theorem OMA.solution : type_of% @OMA.S_mo_19982.main := by
  classical
  constructor
  case right =>
    intro n M p hn hd
    exact ⟨primeBound (p := p) hn hd, bounds M⟩
  intro d D F hf _ h
  have span : ∀ i, Pi.basisFun ℚ ↥(mons D) i ∈ Submodule.span ℚ (cols D F) := by
    intro i
    obtain ⟨A,B,C,he⟩ := h (monomial i.val 1) (by
      intro m hm
      simp [support_monomial] at hm
      subst m
      exact mem.mp i.property)
    have eq : Pi.basisFun ℚ ↥(mons D) i = coeffVec D (monomial i.val 1) := by
      funext j
      by_cases hij : i = j
      · subst j
        simp [coeffVec, coeff_monomial]
      · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        simp [coeffVec, coeff_monomial, Ne.symm hij, hne]
    rw [eq, he, plus, plus]
    exact Submodule.add_mem _ (Submodule.add_mem _ (inSpan hf D 0 A) (inSpan hf D 1 B))
      (inSpan hf D 2 C)
  obtain ⟨b,hb,hc⟩ := select _ span
  unfold cols at hc
  change ∀ i, ∃ v s, (colP F v s).support ⊆ mons D ∧
    b i = fun j => ((coeff j.val (colP F v s) : ℤ) : ℚ) at hc
  choose v s hs he using hc
  let M : Matrix ↥(mons D) ↥(mons D) ℤ :=
    Matrix.of fun i j => coeff i.val (colP F (v j) (s j))
  have hn : M.det ≠ 0 := by
    have eq : ((Int.castRingHom ℚ).mapMatrix M).col = b := by
      funext i
      rw [he i]
      rfl
    have hu := Matrix.mulVec_injective_iff_isUnit.mp
      (Matrix.mulVec_injective_iff.mpr (eq.symm ▸ hb :
        LinearIndependent ℚ ((Int.castRingHom ℚ).mapMatrix M).col))
    have hz := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    rw [← RingHom.map_det] at hz
    exact fun h0 => hz (by rw [h0,map_zero])
  have bound : M.det.natAbs ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^
      ((D + 2).choose 2) := by
    have card : Fintype.card ↥(mons D) = (D + 2).choose 2 := by
      rw [Fintype.card_coe, mons, card_finsuppAntidiag_nat_eq_choose, card_univ,
        Fintype.card_fin, show 3 + D - 1 = D + 2 by omega,
        ← Nat.choose_symm (show 2 ≤ D + 2 by omega), Nat.add_sub_cancel]
    obtain ⟨h₁,h₂⟩ := bounds M
    apply (h₁.trans h₂).trans
    rw [← card, ← card_univ, ← prod_const]
    exact prod_le_prod' fun j _ => normCol hf (v j) (s j) D
  refine ⟨M.det, hn, bound, ?_⟩
  intro p _ K _ _ x hx hx'
  suffices hd : (p : ℤ) ∣ M.det from ⟨hd, (primeBound (p := p) hn hd).trans bound⟩
  rw [← CharP.intCast_eq_zero_iff K p]
  change Int.castRingHom K M.det = 0
  rw [RingHom.map_det]
  by_contra hne
  have inj := Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  let y : ↥(mons D) → K := fun i => ∏ j ∈ i.val.support, x j ^ i.val j
  have hy : y = 0 := by
    apply inj
    simp only [zero_vecMul]
    funext j
    exact vanish (hs j) x (hx' (v j))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hj' : x j ≠ 0 := hj
  have hm : Finsupp.single j D ∈ mons D := by
    rw [mem]
    fin_cases j <;> simp [deg]
  have hz := congrFun hy ⟨_,hm⟩
  change (Finsupp.single j D).prod (fun k n => x k ^ n) = 0 at hz
  rw [Finsupp.prod_single_index (by simp)] at hz
  exact pow_ne_zero D hj' hz
