import OMAStatements.S_mo_384272
-- ID: mo-384272
-- UTC: 2026-12-25T19:41:30Z
-- SHA: b663f91a8ed21e6232a214cb5c43d5f4bde6b517
-- Model: unknown
open MvPolynomial
set_option maxHeartbeats 3200000 in
theorem OMA.solution : type_of% @OMA.S_mo_384272.main := by
  classical
  intro k _ _ n I hi hh
  let Q := MvPolynomial (Fin n) k ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hi
  have step {Q : Type} [CommRing Q] [Nontrivial Q] [Algebra k Q] {m : ℕ} (p : MvPolynomial (Fin m) k) (d : ℕ) (hp : p.IsHomogeneous d)
      (v : Fin m → k) (hv : eval v p ≠ 0)
      (y : Fin m → Q) (hy : aeval y p = 0)
      (t : Q) (B : Subalgebra k Q) (J : Ideal Q)
      (hb : ∀ i, y i - algebraMap k Q (v i) * t ∈ B)
      (hj : ∀ i, y i - algebraMap k Q (v i) * t ∈ J) :
      IsIntegral B t ∧ t ∈ J.radical := by
    let b : Fin m → B := fun i => ⟨_, hb i⟩
    let z : Fin m → Polynomial B := fun i =>
      Polynomial.C (b i) + Polynomial.C (algebraMap k B (v i)) * Polynomial.X
    have hz (i) : (z i).natDegree ≤ 1 := by
      unfold z
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    let r := Ideal.Quotient.mkₐ k J
    have hr (i) : r (y i) = r (algebraMap k Q (v i)) * r t := by
      have h : r (y i - algebraMap k Q (v i) * t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hj i)
      rwa [map_sub, map_mul, sub_eq_zero] at h
    have aux (f : MvPolynomial (Fin m) k) (e : ℕ) (hf : f.IsHomogeneous e) :
        (aeval z f).natDegree ≤ e ∧
        (aeval z f).coeff e = algebraMap k B (eval v f) ∧
        r (aeval y f) = r (algebraMap k Q (eval v f)) * r t ^ e := by
      induction hf using IsWeightedHomogeneous.induction_on with
      | zero => simp
      | add f g _ _ a c =>
        simp only [map_add, Polynomial.coeff_add, a.2.1, c.2.1, a.2.2, c.2.2, add_mul]
        exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le a.1 c.1), trivial, trivial⟩
      | monomial s u hs =>
        subst e
        induction s using Finsupp.induction with
        | zero => simp [← C_apply, Polynomial.algebraMap_apply]
        | single_add i l s _ _ ih =>
          rw [add_comm, monomial_add_single, map_add, Finsupp.weight_single]
          simp only [Pi.one_apply, smul_eq_mul, mul_one, map_mul, map_pow, aeval_X, eval_X, hr]
          have hpow : (z i ^ l).natDegree ≤ l := Polynomial.natDegree_pow_le.trans
            (by simpa using Nat.mul_le_mul_left l (hz i))
          refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 hpow), ?_, ?_⟩
          · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ih.1 hpow, ih.2.1]
            have h := Polynomial.coeff_pow_of_natDegree_le (m := l) (hz i)
            simp only [mul_one] at h
            rw [h]
            simp [z]
          · rw [ih.2.2, pow_add, mul_pow]
            ring
    obtain ⟨hle, hcoeff, hmod⟩ := aux p d hp
    have hu := (isUnit_iff_ne_zero.mpr hv).map (algebraMap k B)
    rw [← hcoeff] at hu
    have hu' : IsUnit (aeval z p).leadingCoeff := by
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hu.ne_zero]
    constructor
    · have he : ((Polynomial.aeval t : Polynomial B →ₐ[B] Q).restrictScalars k).comp (aeval z) = aeval y := by
        ext i
        simp [z, b, ← IsScalarTower.algebraMap_apply k B Q]
      have hroot : Polynomial.aeval t (aeval z p) = (0 : Q) := (DFunLike.congr_fun he p).trans hy
      refine ⟨_, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu', ?_⟩
      change Polynomial.aeval t ((hu'.unit⁻¹).val • aeval z p) = 0
      rw [map_smul, hroot, smul_zero]
    · rw [hy, map_zero] at hmod
      exact ⟨d, Ideal.Quotient.eq_zero_iff_mem.mp (show r (t ^ d) = 0 by
        rw [map_pow]
        exact ((isUnit_iff_ne_zero.mpr hv).map (algebraMap k Q) |>.map r).mul_right_eq_zero.mp hmod.symm)⟩
  let good (m : ℕ) := ∃ l : Fin m → MvPolynomial (Fin n) k,
    (∀ i, (l i).IsHomogeneous 1) ∧
    ∀ (B : Subalgebra k Q) (J : Ideal Q),
      (∀ t : Q, IsIntegral B t → t ∈ B) → J.radical = J →
      (∀ i, q (l i) ∈ B ∧ q (l i) ∈ J) →
      ∀ i : Fin n, q (X i) ∈ B ∧ q (X i) ∈ J
  have gn : good n := ⟨X, isHomogeneous_X k, fun _ _ _ _ h => h⟩
  have ex : ∃ m, good m := ⟨n, gn⟩
  let m := Nat.find ex
  have mn : m ≤ n := Nat.find_min' ex gn
  obtain ⟨l, hl, hgen⟩ := (show good m from Nat.find_spec ex)
  let g := q.comp (aeval l)
  have ginj : Function.Injective g := by
    by_contra hn
    rw [injective_iff_map_eq_zero] at hn
    push Not at hn
    obtain ⟨f, hf, hf0⟩ := hn
    let s := Finset.range (f.totalDegree + 1)
    have hsum : ∑ i ∈ s, homogeneousComponent i f = f := sum_homogeneousComponent _
    obtain ⟨d, hd, hne⟩ : ∃ d ∈ s, homogeneousComponent d f ≠ 0 := by
      by_contra! h
      exact hf0 (hsum.symm.trans (Finset.sum_eq_zero h))
    let p := homogeneousComponent d f
    have hp : p.IsHomogeneous d := homogeneousComponent_isHomogeneous _ _
    have hcomp (i) : (aeval l (homogeneousComponent i f)).IsHomogeneous i := by
      simpa using (homogeneousComponent_isHomogeneous i f).aeval l hl
    have hrel : aeval l p ∈ I := by
      have h := hh _ (show aeval l f ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp hf) d
      have h' := congrArg (fun x => homogeneousComponent d (aeval l x)) hsum
      simp only [map_sum, fun i => homogeneousComponent_of_mem (m := d) (hcomp i),
        Finset.sum_ite_eq, if_pos hd] at h'
      rw [← h'] at h
      exact h
    let y : Fin m → Q := fun i => q (l i)
    have hgy : g = aeval y := by ext i; simp [g, y]
    have hy : aeval y p = 0 := hgy ▸ (show g p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hrel)
    obtain ⟨v, hv⟩ : ∃ v, eval v p ≠ 0 := by
      by_contra! h
      exact hne (hp.eq_zero_of_forall_eval_eq_zero h)
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      apply hv
      rw [show v = 0 from funext h, eval_zero, constantCoeff_eq]
      have h0 := homogeneousComponent_of_mem (m := 0) hp
      rw [homogeneousComponent_zero] at h0
      apply (algebraMap k Q).injective
      rw [map_zero, ← aeval_C y, h0]
      split
      · exact hy
      · exact map_zero _
    have minimal : ∀ a, good a → m ≤ a := fun _ h => Nat.find_min' ex h
    clear_value m
    cases m with
    | zero => exact Fin.elim0 j
    | succ a =>
      apply Nat.not_succ_le_self a
      apply minimal
      let T := C (v j)⁻¹ * l j
      let u := fun i => l i - C (v i) * T
      refine ⟨fun i => u (j.succAbove i), fun i => (hl _).sub (((hl j).C_mul _).C_mul _), ?_⟩
      intro B J hc hJ hu
      apply hgen B J hc hJ
      have hall (i) : q (u i) ∈ B ∧ q (u i) ∈ J := by
        by_cases e : i = j
        · subst i
          unfold u T
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hj, map_one, one_mul, sub_self, map_zero]
          exact ⟨B.zero_mem, J.zero_mem⟩
        · obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq e
          exact hu w
      have hsub (i) : y i - algebraMap k Q (v i) * q T ∈ B ∧
          y i - algebraMap k Q (v i) * q T ∈ J := by
        have h := hall i
        unfold u at h
        rw [map_sub, map_mul, show q (C (v i)) = algebraMap k Q (v i) from q.commutes _] at h
        exact h
      obtain ⟨ht, ht'⟩ := step p d hp v hv y hy (q T) B J (fun i => (hsub i).1) (fun i => (hsub i).2)
      rw [hJ] at ht'
      intro i
      change y i ∈ B ∧ y i ∈ J
      have hb := B.add_mem (hsub i).1 (B.mul_mem (B.algebraMap_mem (v i)) (hc _ ht))
      have hj' := J.add_mem (hsub i).2 (J.mul_mem_left (algebraMap k Q (v i)) ht')
      rw [sub_add_cancel] at hb hj'
      exact ⟨hb, hj'⟩
  let R := MvPolynomial (Fin m) k
  letI : Algebra R Q := g.toRingHom.toAlgebra
  have tower : IsScalarTower k R Q := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let B := (integralClosure R Q).restrictScalars k
  let J := Ideal.span (Set.range fun i => q (l i))
  have hc (t : Q) (ht : IsIntegral B t) : t ∈ B :=
    isIntegral_trans (R := R) (A := integralClosure R Q) t ht
  have hbase (i) : q (l i) ∈ B ∧ q (l i) ∈ J.radical := by
    refine ⟨?_, Ideal.le_radical (Ideal.subset_span (Set.mem_range_self i))⟩
    have e : q (l i) = algebraMap R Q (X i) := by
      change _ = g (X i)
      simp [g]
    rw [e]
    exact isIntegral_algebraMap
  have hX := hgen B J.radical hc (Ideal.radical_idem _) hbase
  have integral : g.toRingHom.IsIntegral := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
    change q f ∈ B
    induction f using MvPolynomial.induction_on with
    | C a => exact (show q (C a) = algebraMap k Q a from q.commutes a).symm ▸ B.algebraMap_mem a
    | add f g hf hg => rw [map_add]; exact B.add_mem hf hg
    | mul_X f i hf => rw [map_mul]; exact B.mul_mem hf (hX i).1
  have ft : Algebra.FiniteType k Q := .of_surjective q (Ideal.Quotient.mkₐ_surjective k I)
  have he : algebraMap k Q = g.toRingHom.comp (algebraMap k R) := RingHom.ext fun a => (g.commutes a).symm
  refine ⟨m, mn, l, hl, ginj, integral.to_finite
    (he ▸ RingHom.finiteType_algebraMap.mpr ft).of_comp_finiteType, integral, ?_⟩
  intro x hx
  let r := Ideal.Quotient.mkₐ k J.radical
  have hzero : r.comp q = aeval (0 : Fin n → Q ⧸ J.radical) := by
    ext i
    rw [AlgHom.comp_apply, aeval_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hX i).2
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change r.comp q x = 0
  rw [hzero, aeval_zero, hx, map_zero]

