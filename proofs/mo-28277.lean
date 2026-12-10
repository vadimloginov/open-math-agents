import OMAStatements.S_mo_28277
import Mathlib

-- Problem: mo-28277
-- Upstream: https://mathoverflow.net/questions/28277
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_28277

open MvPolynomial Finsupp OMA.S_mo_28277

noncomputable def fac {n : ℕ} (e : Fin n →₀ ℕ) : ℝ :=
  ∏ j, ((e j).factorial : ℝ)

lemma fac_ne {n : ℕ} (e : Fin n →₀ ℕ) : fac e ≠ 0 := by
  unfold fac
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)

lemma coeff_dpow {n : ℕ} (a b : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) ℝ) :
    coeff b (dpow a f) = coeff (b + a) f * (fac (b + a) / fac b) := by
  classical
  unfold dpow
  rw [coeff_sum, Finset.sum_eq_single (b + a)]
  · have h : a ≤ b + a := le_add_self
    simp only [h, coeff_monomial, add_tsub_cancel_right, ↓reduceIte]
    congr 1
    unfold fac
    rw [Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finsupp.add_apply]
    apply (eq_div_iff (by positivity)).2
    exact_mod_cast (show (b i + a i).descFactorial (a i) * (b i).factorial = (b i + a i).factorial from by
      simpa [mul_comm] using Nat.factorial_mul_descFactorial (n := b i + a i) (k := a i) (by omega))
  · intro e he hn
    by_cases h : a ≤ e
    · simp only [h, if_true, coeff_monomial]
      apply if_neg
      intro heq
      apply hn
      rw [← heq, tsub_add_cancel_of_le h]
    · simp [h]
  · intro h
    have hz : coeff (b + a) f = 0 := by simpa [MvPolynomial.mem_support_iff] using h
    simp [hz]

lemma dpow_zero {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    dpow 0 f = f := by
  ext b
  simp [coeff_dpow, fac_ne]

lemma dpow_add_f {n : ℕ} (a : Fin n →₀ ℕ) (f g : MvPolynomial (Fin n) ℝ) :
    dpow a (f + g) = dpow a f + dpow a g := by
  ext b
  simp [coeff_dpow, add_mul]

lemma dpow_zero_f {n : ℕ} (a : Fin n →₀ ℕ) :
    dpow a (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  ext b
  simp [coeff_dpow]

lemma dpow_comp {n : ℕ} (a b : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) ℝ) :
    dpow a (dpow b f) = dpow (a + b) f := by
  ext e
  simp only [coeff_dpow, add_assoc]
  field_simp [fac_ne]

lemma dpow_single {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    dpow (Finsupp.single i 1) f = pderiv i f := by
  ext b
  rw [coeff_dpow, coeff_pderiv]
  congr 1
  unfold fac
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
  · simp [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    field_simp
  · intro j _ hj
    have hji : i ≠ j := Ne.symm hj
    simp [Finsupp.add_apply, hji, Nat.factorial_ne_zero]
  · simp


abbrev P (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev S (n : ℕ) := MvPolynomial (Fin n) (P n)

lemma act_zero {n : ℕ} (f : P n) : act (0 : S n) f = 0 := by
  simp [act]

lemma act_add {n : ℕ} (D E : S n) (f : P n) :
    act (D + E) f = act D f + act E f := by
  change Finsupp.sum (AddMonoidAlgebra.coeff D + AddMonoidAlgebra.coeff E) (fun a c => c * dpow a f) =
    Finsupp.sum (AddMonoidAlgebra.coeff D) (fun a c => c * dpow a f) +
      Finsupp.sum (AddMonoidAlgebra.coeff E) (fun a c => c * dpow a f)
  exact Finsupp.sum_add_index' (by simp) (by intros; apply add_mul)

lemma act_mon {n : ℕ} (a : Fin n →₀ ℕ) (c f : P n) :
    act (monomial a c) f = c * dpow a f := by
  change (Finsupp.single a c).sum (fun a c => c * dpow a f) = _
  exact Finsupp.sum_single_index (by simp)

lemma act_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (D : ι → S n) (f : P n) :
    act (∑ i ∈ s, D i) f = ∑ i ∈ s, act (D i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, act_add, ih]

lemma left_deriv {n : ℕ} (i : Fin n) (D : S n) :
    ∃ E : S n, ∀ f : P n, pderiv i (act D f) = act E f := by
  induction D using MvPolynomial.induction_on' with
  | monomial a c =>
    refine ⟨monomial a (pderiv i c) + monomial (Finsupp.single i 1 + a) c, ?_⟩
    intro f
    rw [act_add, act_mon, act_mon, act_mon, pderiv_mul]
    rw [← dpow_single i (dpow a f), dpow_comp]
  | add D E hD hE =>
    obtain ⟨D', hD'⟩ := hD
    obtain ⟨E', hE'⟩ := hE
    exact ⟨D' + E', fun f => by simp [act_add, hD', hE']⟩

lemma left_lap {n : ℕ} (D : S n) :
    ∃ E : S n, ∀ f : P n, lap (act D f) = act E f := by
  classical
  have H (i : Fin n) : ∃ E : S n, ∀ f : P n, pderiv i (pderiv i (act D f)) = act E f := by
    obtain ⟨B, hB⟩ := left_deriv i D
    obtain ⟨E, hE⟩ := left_deriv i B
    exact ⟨E, fun f => by rw [hB, hE]⟩
  choose E hE using H
  exact ⟨∑ i, E i, fun f => by simp [lap, act_finset_sum, hE]⟩

noncomputable def shift {n : ℕ} (x : Fin n → ℝ) : P n →ₐ[ℝ] P n :=
  aeval (fun i => X i + C (x i))

lemma shift_pderiv {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (f : P n) :
    pderiv i (shift x f) = shift x (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    have hj : pderiv i (shift x (X j)) = shift x (pderiv i (X j)) := by
      by_cases h : i = j
      · subst j; simp [shift]
      · rw [pderiv_X_of_ne (Ne.symm h), map_zero]
        rw [show shift x (X j) = X j + C (x j) by simp [shift]]
        rw [map_add, pderiv_X_of_ne (Ne.symm h), pderiv_C, add_zero]
    simp only [map_mul, pderiv_mul, hf, hj, map_add]

lemma shift_dpow {n : ℕ} (x : Fin n → ℝ) (a : Fin n →₀ ℕ) (f : P n) :
    dpow a (shift x f) = shift x (dpow a f) := by
  have H (k : ℕ) : ∀ a : Fin n →₀ ℕ, Finsupp.degree a = k →
      dpow a (shift x f) = shift x (dpow a f) := by
    intro a ha
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      by_cases hz : a = 0
      · simp [hz, dpow_zero]
      · have hs : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr hz
        obtain ⟨i, hi⟩ := hs
        have hpos : 0 < a i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : Finsupp.single i 1 ≤ a := by
          intro j
          by_cases hj : i = j
          · subst j; simpa using (show 1 ≤ a i by omega)
          · simp [hj]
        let b := a - Finsupp.single i 1
        have hb : Finsupp.single i 1 + b = a := add_tsub_cancel_of_le hle
        have hbdeg : Finsupp.degree b < k := by
          have hh := congrArg Finsupp.degree hb
          simp [ha] at hh
          omega
        rw [← hb, ← dpow_comp, ← dpow_comp, ih _ hbdeg _ rfl, dpow_single, dpow_single, shift_pderiv]
  exact H _ a rfl

lemma shift_lap {n : ℕ} (x : Fin n → ℝ) (f : P n) :
    lap (shift x f) = shift x (lap f) := by
  simp [lap, shift_pderiv, map_sum]

lemma eval_shift {n : ℕ} (x y : Fin n → ℝ) (f : P n) :
    eval x (shift y f) = eval (x + y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    simp [shift, Pi.add_apply]


noncomputable def jet {n : ℕ} (B : S n) : P n →ₗ[ℝ] P n where
  toFun f := ∑ a ∈ B.support, (coeff a f * fac a) • coeff a B
  map_add' f g := by
    simp only [coeff_add, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [coeff_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_smul, Finset.smul_sum]

lemma jet_apply {n : ℕ} (B : S n) (f : P n) :
    jet B f = ∑ a ∈ B.support, (coeff a f * fac a) • coeff a B := rfl

lemma eval_dpow_zero {n : ℕ} (a : Fin n →₀ ℕ) (f : P n) :
    eval 0 (dpow a f) = coeff a f * fac a := by
  rw [eval_zero, constantCoeff_eq, coeff_dpow]
  simp [fac]

lemma eval_jet {n : ℕ} (B : S n) (x : Fin n → ℝ) (f : P n) :
    eval x (jet B (shift x f)) = eval x (act B f) := by
  rw [jet_apply, act, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Algebra.smul_def, map_mul (eval x), map_mul (eval x) (coeff a B)]
  have h : eval x (algebraMap ℝ (P n) (coeff a (shift x f) * fac a)) =
      eval x (dpow a f) := by
    rw [show algebraMap ℝ (P n) = C by rfl, eval_C]
    rw [← eval_dpow_zero, shift_dpow, eval_shift, zero_add]
  rw [h, mul_comm]

lemma jet_annihilates {n : ℕ} (B : S n)
    (h : ∀ f : P n, lap f = 0 → act B f = 0) :
    ∀ f : P n, lap f = 0 → jet B f = 0 := by
  intro f hf
  apply MvPolynomial.funext
  intro x
  have hs : lap (shift (-x) f) = 0 := by rw [shift_lap, hf, map_zero]
  have H := eval_jet B x (shift (-x) f)
  rw [h _ hs, map_zero] at H
  have he : shift x (shift (-x) f) = f := by
    apply MvPolynomial.funext
    intro y
    rw [eval_shift, eval_shift, add_neg_cancel_right]
  rw [he] at H
  simpa using H

noncomputable def lapL (n : ℕ) : P n →ₗ[ℝ] P n :=
  ∑ i : Fin n, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

lemma lapL_apply {n : ℕ} (f : P n) : lapL n f = lap f := by
  simp [lapL, lap, LinearMap.sum_apply]

lemma factor_linear {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module ℝ V] [Module ℝ W] [Module ℝ U] (L : V →ₗ[ℝ] W) (J : V →ₗ[ℝ] U)
    (h : ∀ v, L v = 0 → J v = 0) :
    ∃ T : W →ₗ[ℝ] U, ∀ v, T (L v) = J v := by
  have hk : L.ker ≤ J.ker := by
    intro v hv
    exact LinearMap.mem_ker.mpr (h v (LinearMap.mem_ker.mp hv))
  let T0 : L.range →ₗ[ℝ] U :=
    (L.ker.liftQ J hk).comp L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨T, hT⟩ := LinearMap.exists_extend T0
  refine ⟨T, fun v => ?_⟩
  have H := LinearMap.congr_fun hT (L.quotKerEquivRange (Submodule.Quotient.mk v))
  simpa [T0, LinearMap.quotKerEquivRange_apply_mk, Submodule.liftQ_apply] using H

lemma jet_mon {n : ℕ} (B : S n) (a : Fin n →₀ ℕ) (r : ℝ) :
    jet B (monomial a r) = (r * fac a) • coeff a B := by
  classical
  rw [jet_apply, Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    simp [coeff_monomial, Ne.symm hba]
  · intro ha
    have hz := MvPolynomial.notMem_support_iff.mp ha
    simp [hz]

noncomputable def cut (n N : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finsupp.finite_of_degree_le N).toFinset

lemma mem_cut {n N : ℕ} {a : Fin n →₀ ℕ} :
    a ∈ cut n N ↔ Finsupp.degree a ≤ N := by
  simp [cut]

noncomputable def symb {n : ℕ} (N : ℕ) (T : P n →ₗ[ℝ] P n) : S n :=
  ∑ a ∈ cut n N, monomial a ((fac a)⁻¹ • T (monomial a 1))

lemma coeff_symb {n : ℕ} (N : ℕ) (T : P n →ₗ[ℝ] P n) (a : Fin n →₀ ℕ) :
    coeff a (symb N T) = if Finsupp.degree a ≤ N then (fac a)⁻¹ • T (monomial a 1) else 0 := by
  classical
  simp [symb, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_cut]

lemma jet_symb_mon {n : ℕ} (N : ℕ) (T : P n →ₗ[ℝ] P n) (a : Fin n →₀ ℕ) (r : ℝ) :
    jet (symb N T) (monomial a r) =
      if Finsupp.degree a ≤ N then T (monomial a r) else 0 := by
  rw [jet_mon, coeff_symb]
  split_ifs with h
  · rw [smul_smul, mul_assoc, mul_inv_cancel₀ (fac_ne a), mul_one,
      ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  · simp


lemma lap_mon_degree {n : ℕ} (e a : Fin n →₀ ℕ) (r : ℝ)
    (ha : a ∈ (lap (monomial e r)).support) :
    Finsupp.degree e = Finsupp.degree a + 2 := by
  classical
  have hn := MvPolynomial.mem_support_iff.mp ha
  simp only [lap, coeff_sum, coeff_pderiv, coeff_monomial] at hn
  by_contra H
  apply hn
  apply Finset.sum_eq_zero
  intro i hi
  have hne : e ≠ a + Finsupp.single i 1 + Finsupp.single i 1 := by
    intro he
    apply H
    rw [he]
    simp
  simp [hne]

lemma jet_symb_low {n : ℕ} (N : ℕ) (T : P n →ₗ[ℝ] P n) (f : P n)
    (h : ∀ a ∈ f.support, Finsupp.degree a ≤ N) :
    jet (symb N T) f = T f := by
  conv_lhs => rw [MvPolynomial.as_sum f]
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [jet_symb_mon, if_pos (h a ha)]

lemma jet_symb_high {n : ℕ} (N : ℕ) (T : P n →ₗ[ℝ] P n) (f : P n)
    (h : ∀ a ∈ f.support, N < Finsupp.degree a) :
    jet (symb N T) f = 0 := by
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [jet_symb_mon, if_neg (not_le.mpr (h a ha))]

lemma jet_factor {n : ℕ} (B : S n) (h : ∀ f : P n, lap f = 0 → jet B f = 0) :
    ∃ E : S n, ∀ f : P n, jet E (lap f) = jet B f := by
  classical
  obtain ⟨T, hT⟩ := factor_linear (lapL n) (jet B) (fun f hf => h f (by simpa [lapL_apply] using hf))
  let N := B.support.sup Finsupp.degree
  refine ⟨symb N T, ?_⟩
  intro f
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [← lapL_apply, map_add, map_add, map_add, lapL_apply, lapL_apply, hf, hg]
  | monomial e r =>
    by_cases he : Finsupp.degree e ≤ N + 2
    · rw [jet_symb_low]
      · simpa [lapL_apply] using hT (monomial e r)
      · intro a ha
        have H := lap_mon_degree e a r ha
        omega
    · rw [jet_symb_high, jet_mon]
      · have he' : e ∉ B.support := by
          intro he'
          have hh : Finsupp.degree e ≤ N := Finset.le_sup he'
          omega
        rw [MvPolynomial.notMem_support_iff.mp he', smul_zero]
      · intro a ha
        have H := lap_mon_degree e a r ha
        omega

lemma act_factor {n : ℕ} (B : S n) (h : ∀ f : P n, lap f = 0 → act B f = 0) :
    ∃ E : S n, ∀ f : P n, act B f = act E (lap f) := by
  obtain ⟨E, hE⟩ := jet_factor B (jet_annihilates B h)
  refine ⟨E, fun f => MvPolynomial.funext (fun x => ?_)⟩
  rw [← eval_jet, ← eval_jet, ← shift_lap, hE]

end OMA.Aux_mo_28277

theorem OMA.solution : type_of% @OMA.S_mo_28277.main := by
  intro m D h
  obtain ⟨B, hB⟩ := OMA.Aux_mo_28277.left_lap D
  obtain ⟨E, hE⟩ := OMA.Aux_mo_28277.act_factor B (fun f hf => (hB f).symm.trans (h f hf))
  exact ⟨E, fun f => (hB f).trans (hE f)⟩
