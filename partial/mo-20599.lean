import Mathlib
-- ID: mo-20599
-- UTC: 2026-12-23T14:51:17Z
-- SHA: 4cb200ed833130e734d206a2fcfe87b56854ffc9
-- Model: GPT-6

-- The necessary direction is partial_5. For sufficiency it remains to combine
-- the derivative and contraction arguments and handle the inseparable fiber
-- where the residue of t has no p-th root in the base residue field.
open IsLocalRing
set_option maxHeartbeats 1000000

theorem OMA.partial_1 {R : Type} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hreg : x ∈ nonZeroDivisors R) (hx : x ∈ maximalIdeal R) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ↔ x ∉ (maximalIdeal R)^2 := by
  classical
  let I := Ideal.span {x}
  let S := R ⧸ I
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hi : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hx
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (Ideal.IsMaximal.ne_top inferInstance) hi)
  have : IsLocalRing S := IsLocalRing.of_surjective' f hf
  have hm := map_maximalIdeal_of_surjective f hf
  have hd : ringKrullDim S + 1 = (maximalIdeal R).spanFinrank :=
    (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hreg hx).trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  change IsRegularLocalRing S ↔ _
  constructor
  · intro hs hsq
    obtain ⟨s, hc, he⟩ := (IsNoetherian.noetherian (maximalIdeal S)).exists_span_finset_card_eq_spanFinrank
    choose g hg using (show ∀ y, ∃ z, f z = y from hf)
    have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
    let J : Ideal R := Ideal.span (g '' (s : Set S))
    have hj : J.map f = maximalIdeal S := by
      unfold J
      rw [Ideal.map_span, Set.image_image]
      simpa only [hg, Set.image_id'] using congrArg (Ideal.span (α := S))
        (show (fun y => f (g y)) '' (s : Set S) = s by simp [hg]) |>.trans he
    have hcj : (maximalIdeal S).comap f = J ⊔ I := by
      rw [← hj, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot]
      simp [f]
    have hle : maximalIdeal R ≤ J ⊔ I := by
      rw [← hcj, ← hm]
      exact Ideal.le_comap_map
    have hji : J ≤ maximalIdeal R := by
      rw [← show (maximalIdeal S).comap f = maximalIdeal R by
        rw [← hm, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot]
        simpa [f] using sup_eq_left.mpr hi, hcj]
      exact le_sup_left
    have hEq : maximalIdeal R = J := by
      apply le_antisymm _ hji
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R)
        (IsNoetherian.noetherian _) (jacobson_eq_maximalIdeal _ bot_ne_top).ge
      rw [pow_two] at hsq
      exact hle.trans (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hsq) _)
    have hcard : (maximalIdeal R).spanFinrank ≤ (maximalIdeal S).spanFinrank := by
      rw [hEq, ← hc]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (s.finite_toSet.image g)).trans ?_
      simpa using Set.ncard_image_le (s := (s : Set S)) (f := g)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), ← Nat.cast_one,
      ← Nat.cast_add] at hd
    have heq : (maximalIdeal S).spanFinrank + 1 = (maximalIdeal R).spanFinrank :=
      Nat.cast_injective (R := WithBot ℕ∞) hd
    omega
  · intro hsq
    obtain ⟨s, hc, he⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
    have hmem {y} (hy : y ∈ s) : y ∈ maximalIdeal R := he ▸ Submodule.subset_span hy
    obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.mp (he.symm ▸ hx : x ∈ Submodule.span R (s : Set R))
    simp only [smul_eq_mul] at ha
    obtain ⟨y, hy, hu⟩ : ∃ y ∈ s, IsUnit (a y) := by
      by_contra! h
      apply hsq
      rw [← ha, pow_two]
      exact Ideal.sum_mem _ (fun i hi => Ideal.mul_mem_mul (h i hi) (hmem hi))
    let J : Ideal S := Ideal.span (f '' (s.erase y : Set R))
    have hrest (z : R) (hz : z ∈ s.erase y) : f z ∈ J :=
      Ideal.subset_span ⟨z, hz, rfl⟩
    have hyj : f y ∈ J := by
      apply (J.unit_mul_mem_iff_mem (hu.map f)).mp
      have hz := congrArg f ha
      rw [← Finset.add_sum_erase _ _ hy, map_add, map_mul, map_sum,
        show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))] at hz
      rw [eq_neg_of_add_eq_zero_left hz]
      exact J.neg_mem (Ideal.sum_mem _ fun z hz => by rw [map_mul]; exact J.mul_mem_left _ (hrest z hz))
    have hEq : maximalIdeal S = J := by
      rw [← hm, ← show Ideal.span (s : Set R) = maximalIdeal R from he, Ideal.map_span]
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro _ ⟨z, hz, rfl⟩
        by_cases h : z = y
        · exact h ▸ hyj
        exact hrest z (Finset.mem_erase.mpr ⟨h, hz⟩)
      exact Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    have hcard : (maximalIdeal S).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
      rw [hEq, ← hc]
      have h : J.spanFinrank ≤ (s.erase y).card := by
        refine (Submodule.spanFinrank_span_le_ncard_of_finite ((s.erase y).finite_toSet.image f)).trans ?_
        simpa only [Set.ncard_coe_finset] using Set.ncard_image_le (s := (s.erase y : Set R)) (f := f)
      exact (Nat.add_le_add_right h 1).trans_eq (Finset.card_erase_add_one hy)
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have h : ((maximalIdeal S).spanFinrank : WithBot ℕ∞) + 1 ≤ ringKrullDim S + 1 := by
      rw [hd]
      exact_mod_cast hcard
    rw [← Nat.cast_one (R := WithBot ℕ∞), ENat.WithBot.add_le_add_natCast_right_iff] at h
    exact h

theorem OMA.partial_2 {R : Type} [CommRing R] [IsRegularRing R]
    {x : R} (hreg : x ∈ nonZeroDivisors R) :
    IsRegularRing (R ⧸ Ideal.span {x}) ↔
      ∀ (P : Ideal R) [P.IsPrime], x ∈ P →
        algebraMap R (Localization.AtPrime P) x ∉
          (maximalIdeal (Localization.AtPrime P)) ^ 2 := by
  let I := Ideal.span {x}
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have aux (q : Ideal (R ⧸ I)) [q.IsPrime] :
      IsRegularLocalRing (Localization.AtPrime q) ↔
        algebraMap R (Localization.AtPrime (q.comap f)) x ∉
          (maximalIdeal (Localization.AtPrime (q.comap f))) ^ 2 := by
    let P := q.comap f
    let T := Localization.AtPrime P
    let a := algebraMap R T
    have hm : a x ∈ maximalIdeal T :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff T P x).mpr
        (show f x ∈ q by rw [show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (by simp))]; exact q.zero_mem)
    have hr : a x ∈ nonZeroDivisors T :=
      IsLocalization.map_nonZeroDivisors_le P.primeCompl T ⟨x, hreg, rfl⟩
    rw [← OMA.partial_1 hr hm, ← Set.image_singleton, ← Ideal.map_span]
    have hloc : IsLocalization q.primeCompl (T ⧸ I.map a) := by
      rw [← Ideal.map_primeCompl_comap_of_surjective f hf q]
      exact inferInstanceAs (IsLocalization
        (Algebra.algebraMapSubmonoid (R ⧸ I) P.primeCompl) (T ⧸ I.map (algebraMap R T)))
    let e := (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
      (T ⧸ I.map a)).toRingEquiv
    exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e,
      fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩
  rw [isRegularRing_iff]
  constructor
  · intro h P hp hx
    have hi : I ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hx
    have hk : RingHom.ker f ≤ P := by simpa [f] using hi
    have hq := Ideal.map_isPrime_of_surjective hf hk
    have he : (P.map f).comap f = P := by
      rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot]
      simpa [f] using sup_eq_left.mpr hi
    have hn := (aux (P.map f)).mp (h _)
    exact (show ∀ (Q : Ideal R) [Q.IsPrime], Q = P →
      algebraMap R (Localization.AtPrime Q) x ∉ (maximalIdeal (Localization.AtPrime Q)) ^ 2 →
      algebraMap R (Localization.AtPrime P) x ∉ (maximalIdeal (Localization.AtPrime P)) ^ 2
      from by rintro Q hQ rfl; exact id) _ he hn
  · intro h q hq
    apply (aux q).mpr
    apply h
    change f x ∈ q
    rw [show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))]
    exact q.zero_mem

open MvPolynomial

theorem OMA.partial_3 {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n)
    (e : Fin n → ℕ) (he : ∀ i, 0 < e i) (t : A) :
    (∏ i : Fin n, (X i : MvPolynomial (Fin n) A) ^ e i) - C t ∈
      nonZeroDivisors (MvPolynomial (Fin n) A) := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro g hg
  by_contra h
  let i : Fin n := ⟨0, hn⟩
  have aux (s : Finset (Fin n)) (hs : i ∉ s) (b : MvPolynomial (Fin n) A) :
      degreeOf i (b * ∏ j ∈ s, X j ^ e j) = degreeOf i b := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.mem_insert, not_or] at hs
      rw [Finset.prod_insert hj, mul_comm (X j ^ e j), ← mul_assoc,
        degreeOf_mul_X_pow_of_ne _ hs.1, ih hs.2]
  rw [mul_sub, sub_eq_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc] at hg
  have hh := congrArg (degreeOf i) hg
  rw [aux _ (Finset.notMem_erase _ _), degreeOf_mul_X_self_pow_eq_add_of_ne_zero i _ h] at hh
  exact (Nat.not_lt_of_ge (degreeOf_mul_C_le g i t)) (hh ▸ Nat.lt_add_of_pos_right (he i))

theorem OMA.partial_4 {R : Type} [CommRing R] [IsLocalRing R] {p : ℕ}
    (hp : p.Prime) (hc : (p : R) ∈ maximalIdeal R)
    {u v : R} (h : u ^ p - v ^ p ∈ maximalIdeal R) :
    u ^ p - v ^ p ∈ (maximalIdeal R) ^ 2 := by
  have hc' := (residue_eq_zero_iff _).mpr hc
  rw [map_natCast] at hc'
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp).mpr hc'
  have he := (residue_eq_zero_iff _).mpr h
  rw [map_sub, map_pow, map_pow, ← sub_pow_char] at he
  have huv := sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
  rw [← geom_sum₂_mul, pow_two]
  apply Ideal.mul_mem_mul
  · rw [← residue_eq_zero_iff, map_sum]
    trans ∑ _i ∈ Finset.range p, residue R v ^ (p - 1)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul, map_pow, map_pow, huv, ← pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega
    simp [nsmul_eq_mul]
  · rw [← residue_eq_zero_iff, map_sub, huv, sub_self]

theorem OMA.partial_5 {A : Type} [CommRing A] [IsRegularRing A]
    (t : A) (n : ℕ) (hn : 0 < n) (e : Fin n → ℕ) (he : ∀ i, 0 < e i)
    (hs : IsRegularRing (MvPolynomial (Fin n) A ⧸
      Ideal.span {(∏ i : Fin n, X i ^ e i) - C t})) (P : Ideal A) [P.IsPrime] :
    (2 ≤ ∑ i, e i → t ∈ P →
      algebraMap A (Localization.AtPrime P) t ∉
        (maximalIdeal (Localization.AtPrime P)) ^ 2) ∧
    (t ∉ P →
      let p := ringChar (ResidueField (Localization.AtPrime P))
      0 < p → (∀ i, p ∣ e i) →
        ∀ a : Localization.AtPrime P,
          algebraMap A (Localization.AtPrime P) t - a ^ p ∉
            (maximalIdeal (Localization.AtPrime P)) ^ 2) := by
  classical
  let R := Localization.AtPrime P
  let K := ResidueField R
  let L := AlgebraicClosure K
  let b := algebraMap A R
  let c := (algebraMap K L).comp ((residue R).comp b)
  have hc (x : A) : c x = 0 ↔ x ∈ P := by
    change algebraMap K L (residue R (b x)) = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap K L).injective, residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff R P x
  have hpos : 0 < ∑ i, e i :=
    Finset.sum_pos (fun i _ => he i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c t) hpos
  let B := MvPolynomial (Fin n) A
  let ev : B →+* L := eval₂Hom c (fun _ => z)
  let Q := RingHom.ker ev
  have hq : Q.IsPrime := RingHom.ker_isPrime ev
  let F : B := (∏ i, X i ^ e i) - C t
  have hF : F ∈ Q := by
    change ev F = 0
    have hX (i : Fin n) : ev (X i) = z := eval₂Hom_X' _ _ _
    have ht : ev (C t) = c t := eval₂Hom_C _ _ _
    simp only [F, map_sub, map_prod, map_pow, hX, ht, Finset.prod_pow_eq_pow_sum, hz, sub_self]
  let T := Localization.AtPrime Q
  let d := algebraMap B T
  let m := maximalIdeal T
  have hns : d F ∉ m ^ 2 := (OMA.partial_2 (OMA.partial_3 hn e he t)).mp hs Q hF
  have hd (x : B) : d x ∈ m ↔ x ∈ Q := IsLocalization.AtPrime.to_map_mem_maximal_iff T Q x
  let j : A →+* T := d.comp C
  have hj (x : A) : j x ∈ m ↔ x ∈ P := by
    change d (C x) ∈ m ↔ _
    rw [hd]
    change ev (C x) = 0 ↔ _
    rw [show ev (C x) = c x from eval₂Hom_C _ _ _, hc]
  have hu (x : P.primeCompl) : IsUnit (j x) :=
    notMem_maximalIdeal.mp (fun h => x.2 ((hj x).mp h))
  let l : R →+* T := IsLocalization.lift hu
  have hl (x : A) : l (b x) = d (C x) := IsLocalization.lift_eq hu x
  have hle : (maximalIdeal R).map l ≤ m := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R, Ideal.map_map]
    exact Ideal.map_le_iff_le_comap.mpr (fun x hx => by
      change l (b x) ∈ m
      rw [hl]
      exact (hj x).mpr hx)
  have hsquare {x : R} (hx : x ∈ (maximalIdeal R)^2) : l x ∈ m^2 := by
    refine (Ideal.map_le_iff_le_comap (f := l) (K := m^2)).mp ?_ hx
    rw [Ideal.map_pow]
    rw [pow_two, pow_two]
    exact mul_le_mul' hle hle
  constructor
  · intro hn2 ht ht2
    apply hns
    have hz0 := eq_zero_of_pow_eq_zero (hz.trans ((hc t).mpr ht))
    have hX (i : Fin n) : d (X i) ∈ m := by
      rw [hd]
      change ev (X i) = 0
      exact (eval₂Hom_X' c (fun _ => z) i).trans hz0
    unfold F
    rw [map_sub, map_prod, ← hl]
    apply Ideal.sub_mem _ _ (hsquare ht2)
    apply Ideal.pow_le_pow_right hn2
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => by rw [map_pow]; exact Ideal.pow_mem_pow (hX i) _
  · intro _ p hp he' a ha
    have hp' : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right (Nat.ne_of_gt hp)
    have hpc : (p : T) ∈ m := by
      rw [← map_natCast l]
      apply Ideal.map_le_iff_le_comap.mp hle
      rw [← residue_eq_zero_iff, map_natCast]
      exact (ringChar.spec K p).mpr dvd_rfl
    choose k hk using he'
    let u : T := ∏ i, d (X i) ^ k i
    have hpow : d F = u ^ p - d (C t) := by
      unfold F u
      rw [map_sub, map_prod, ← Finset.prod_pow]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [map_pow, hk i, mul_comm, pow_mul]
    have hv := hsquare ha
    rw [map_sub, map_pow, hl] at hv
    have hdiff : u ^ p - (l a) ^ p ∈ m := by
      have h := (hd F).mpr hF
      rw [hpow] at h
      simpa only [sub_add_sub_cancel] using m.add_mem h (Ideal.pow_le_self (by decide : 2 ≠ 0) hv)
    apply hns
    rw [hpow, ← sub_sub_sub_cancel_right (u ^ p) (d (C t)) (l a ^ p)]
    exact Ideal.sub_mem _ (OMA.partial_4 hp' hpc hdiff) hv

theorem OMA.partial_6 {A : Type} [CommRing A] {n : ℕ}
    (t : A) (e : Fin n → ℕ)
    (Q : Ideal (MvPolynomial (Fin n) A)) [hq : Q.IsPrime]
    (hf : (∏ i : Fin n, X i ^ e i) - C t ∈ Q)
    (hs : algebraMap (MvPolynomial (Fin n) A) (Localization.AtPrime Q) ((∏ i : Fin n, X i ^ e i) - C t) ∈
      (maximalIdeal (Localization.AtPrime Q)) ^ 2) :
    ∀ i, (e i : MvPolynomial (Fin n) A) * X i ^ (e i - 1) *
      (∏ j ∈ Finset.univ.erase i, X j ^ e j) ∈ Q := by
  intro i
  let F : MvPolynomial (Fin n) A := (∏ j, X j ^ e j) - C t
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q _, ← Ideal.map_pow] at hs
  obtain ⟨s, hs', hsf⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl (Localization.AtPrime Q)
      (Q^2) F).mp hs
  rw [pow_two] at hsf
  have hd : pderiv i (s * F) ∈ Q := by
    refine Submodule.mul_induction_on (C := fun x => pderiv i x ∈ Q) hsf ?_ ?_
    · intro a ha b hb
      rw [pderiv_mul]
      exact Q.add_mem (Q.mul_mem_left _ hb) (Q.mul_mem_right _ ha)
    · intro a b ha hb
      rw [map_add]
      exact Q.add_mem ha hb
  rw [pderiv_mul] at hd
  have hh : pderiv i F ∈ Q :=
    (hq.mem_or_mem ((Q.add_mem_iff_right (Q.mul_mem_left _ hf)).mp hd)).resolve_left hs'
  have aux (s : Finset (Fin n)) (hi : i ∉ s) :
      pderiv i (∏ j ∈ s, (X j : MvPolynomial (Fin n) A) ^ e j) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.mem_insert, not_or] at hi
      rw [Finset.prod_insert hj, pderiv_mul, ih hi.2, pderiv_pow, pderiv_X_of_ne (Ne.symm hi.1)]
      simp
  unfold F at hh
  rw [map_sub, pderiv_C, sub_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    pderiv_mul, aux _ (Finset.notMem_erase _ _), pderiv_pow, pderiv_X_self, mul_one,
    mul_zero, add_zero] at hh
  exact hh

theorem OMA.partial_7 {A : Type} [CommRing A] [IsRegularRing A]
    (t : A) (n : ℕ) (hn : 0 < n) (e : Fin n → ℕ) (he : ∀ i, 0 < e i)
    (ht : IsUnit t) (hd : ∀ (P : Ideal A) [P.IsPrime], ∃ i, (e i : A) ∉ P) :
    IsRegularRing (MvPolynomial (Fin n) A ⧸
      Ideal.span {(∏ i : Fin n, X i ^ e i) - C t}) := by
  apply (OMA.partial_2 (OMA.partial_3 hn e he t)).mpr
  intro Q hQ hf hs
  obtain ⟨i, hi⟩ := hd (Q.comap C)
  have hc : (e i : MvPolynomial (Fin n) A) ∉ Q := by
    change C (e i : A) ∉ Q at hi
    rwa [map_natCast] at hi
  have hm : (∏ j : Fin n, X j ^ e j) ∉ Q := by
    intro h
    have hh := Q.sub_mem h hf
    rw [sub_sub_cancel] at hh
    exact hQ.ne_top (Q.eq_top_of_isUnit_mem hh (ht.map C))
  have h := OMA.partial_6 t e Q hf hs i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hm
  rcases hQ.mem_or_mem h with h | h
  · have hx := hQ.mem_of_pow_mem _ ((hQ.mem_or_mem h).resolve_left hc)
    exact hm (Q.mul_mem_right _ (Q.pow_mem_of_mem hx _ (he i)))
  exact hm (Q.mul_mem_left _ h)

section
open scoped Polynomial
theorem OMA.partial_8 {R : Type} [CommRing R] [IsLocalRing R]
    (Q : Ideal (Polynomial R)) [Q.IsPrime] (hq : Q.comap Polynomial.C = maximalIdeal R)
    {x : R} {s : Polynomial R} (hs : s ∉ Q)
    (hx : s * Polynomial.C x ∈ Q ^ 2) : x ∈ (maximalIdeal R)^2 := by
  let m := maximalIdeal R
  let J := m.map (Polynomial.C : R →+* Polynomial R)
  have hj : J ≤ Q := Ideal.map_le_iff_le_comap.mpr hq.ge
  have aux (b : Polynomial R) (hb : b ∉ Q) (h : b * Polynomial.C x ∈ J ^ 2) : x ∈ m^2 := by
    have hn : b ∉ J := fun h => hb (hj h)
    unfold J at h hn
    rw [← Ideal.map_pow] at h
    rw [Ideal.mem_map_C_iff] at hn h
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hc := h i
    rw [Polynomial.coeff_mul_C] at hc
    exact ((m^2 : Ideal R).unit_mul_mem_iff_mem (notMem_maximalIdeal.mp hi)).mp hc
  by_cases h : Q = J
  · exact aux s hs (h ▸ hx)
  obtain ⟨g, hg, he⟩ := Polynomial.exists_monic_span_sup_map_eq R Q
    (by rw [hq]; infer_instance) (by rwa [hq])
  rw [hq] at he
  let I := Ideal.span {g}
  change Q = J ⊔ I at he
  have hI : I ≤ Q := he.symm ▸ le_sup_right
  have hle : Q^2 ≤ J^2 ⊔ I := by
    rw [he, pow_two, pow_two, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))
  have hs' : s %ₘ g ∉ Q := by
    intro h
    apply hs
    rw [← Polynomial.modByMonic_add_div s g]
    exact Q.add_mem h (Q.mul_mem_right _ (hI (Ideal.subset_span (by simp))))
  apply aux _ hs'
  have hh : (s * Polynomial.C x) %ₘ g ∈ J^2 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hx)
    rw [← hab, Polynomial.add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr
      (Ideal.mem_span_singleton.mp hb), add_zero]
    unfold J at ha ⊢
    rw [← Ideal.map_pow, Ideal.mem_map_C_iff] at ha ⊢
    let f := Ideal.Quotient.mk (m^2)
    have hz : a.map f = 0 := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha i)
    intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f _ = 0
    rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hg, hz]
    simp
  rw [mul_comm, ← Polynomial.smul_eq_C_mul, ← Polynomial.modByMonicHom_apply,
    map_smul, Polynomial.modByMonicHom_apply, Polynomial.smul_eq_C_mul, mul_comm] at hh
  exact hh
end

section
open scoped Polynomial
theorem OMA.partial_9 {R : Type} [CommRing R] (Q : Ideal R[X]) [hQ : Q.IsPrime]
    {x : R} {s : R[X]} (hs : s ∉ Q) (hx : s * Polynomial.C x ∈ Q ^ 2) :
    ∃ r ∉ Q.comap Polynomial.C, r * x ∈ (Q.comap Polynomial.C)^2 := by
  let q := Q.comap Polynomial.C
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let : Algebra R[X] S := Polynomial.algebra R (Localization.AtPrime q)
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := Q.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (Q : Set R[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ hQ disj
  have eq : Ideal.comap Polynomial.C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (Ideal.comap Polynomial.C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [Ideal.comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← Ideal.comap_comap,
      ← Ideal.under_def R[X], IsLocalization.under_map_of_isPrime_disjoint pc _ hQ disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  have hs' : algebraMap R[X] S s ∉ pS := by
    change s ∉ Ideal.under R[X] pS
    rwa [IsLocalization.under_map_of_isPrime_disjoint pc _ hQ disj]
  have hx' := Ideal.mem_map_of_mem (algebraMap R[X] S) hx
  rw [map_mul, Ideal.map_pow] at hx'
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl
    (Localization.AtPrime q) (q^2) x).mp
  rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal]
  apply OMA.partial_8 pS eq hs'
  change _ * ((Polynomial.C x).map (algebraMap R (Localization.AtPrime q))) ∈ _ at hx'
  rw [Polynomial.map_C] at hx'
  exact hx'
end

theorem OMA.partial_10 {R : Type} [CommRing R] (ι : Type) [Finite ι]
    (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime] {x : R} {s : MvPolynomial ι R}
    (hs : s ∉ Q) (hx : s * C x ∈ Q^2) :
    ∃ r ∉ Q.comap C, r * x ∈ (Q.comap C)^2 := by
  have move {B D : Type} [CommRing B] [CommRing D] (f : B →+* D)
      (g : D →+* B) (h : Function.LeftInverse g f) (J : Ideal B) {b : B}
      (hb : b ∈ J^2) : f b ∈ (J.comap g)^2 := by
    have le : J.map f ≤ J.comap g := Ideal.map_le_iff_le_comap.mpr fun y hy => by
      change g (f y) ∈ J
      rwa [h y]
    have hm := Ideal.mem_map_of_mem f hb
    rw [Ideal.map_pow, pow_two] at hm
    rw [pow_two]
    exact Ideal.mul_mono le le hm
  induction ι using Finite.induction_empty_option with
  | of_equiv e H =>
    let f := MvPolynomial.renameEquiv R e
    have h := move f.symm.toRingEquiv.toRingHom f.toRingEquiv.toRingHom
      f.apply_symm_apply Q hx
    change f.symm (s * C x) ∈ _ at h
    rw [map_mul, show f.symm (C x) = C x from f.symm.commutes x] at h
    have hh := H (Q.comap f.toRingEquiv.toRingHom) (s := f.symm s)
      (by change f (f.symm s) ∉ Q; rwa [f.apply_symm_apply]) h
    have eq : (Q.comap f.toRingEquiv.toRingHom).comap C = Q.comap C := by
      ext a
      change f (C a) ∈ Q ↔ _
      rw [show f (C a) = C a from f.commutes a]
      rfl
    rwa [eq] at hh
  | h_empty =>
    let f := MvPolynomial.isEmptyRingEquiv R PEmpty
    have h := move f.toRingHom f.symm.toRingHom f.symm_apply_apply Q hx
    rw [show f.symm.toRingHom = C from isEmptyRingEquiv_symm_toRingHom R] at h
    refine ⟨f s, ?_, ?_⟩
    · change C (f s) ∉ Q
      rw [← isEmptyRingEquiv_symm_apply R PEmpty]
      change f.symm (f s) ∉ Q
      rwa [f.symm_apply_apply]
    change f (s * C x) ∈ _ at h
    rwa [map_mul, show f (C x) = x by rw [← isEmptyRingEquiv_symm_apply R PEmpty]; exact f.apply_symm_apply x] at h
  | @h_option σ _ IH =>
    let f := MvPolynomial.optionEquivLeft R σ
    let J := Q.comap f.symm.toRingEquiv.toRingHom
    have h := move f.toRingEquiv.toRingHom f.symm.toRingEquiv.toRingHom
      f.symm_apply_apply Q hx
    change f (s * C x) ∈ J^2 at h
    rw [map_mul, show f (C x) = Polynomial.C (C x) from optionEquivLeft_C _ _ _] at h
    obtain ⟨b, hb, hbx⟩ := OMA.partial_9 J (s := f s)
      (by change f.symm (f s) ∉ Q; rwa [f.symm_apply_apply]) h
    have hh := IH (J.comap Polynomial.C) hb hbx
    have eq : (J.comap Polynomial.C).comap C = Q.comap C := by
      ext a
      change f.symm (Polynomial.C (C a)) ∈ Q ↔ _
      rw [← show f (C a) = Polynomial.C (C a) from optionEquivLeft_C _ _ _, f.symm_apply_apply]
      rfl
    rwa [eq] at hh
