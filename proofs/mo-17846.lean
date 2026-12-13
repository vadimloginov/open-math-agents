import OMAStatements.S_mo_17846
import Mathlib

-- Problem: mo-17846
-- Upstream: https://mathoverflow.net/questions/17846
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_17846
open Polynomial IntermediateField OMA.S_mo_17846

lemma eis {R U : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field U] [Algebra R U] [IsFractionRing R U]
    {w : R} (hw : Irreducible w) {n : ℕ} (hn : 0 < n) :
    Irreducible (X ^ n - C (algebraMap R U w)) := by
  have hm := monic_X_pow_sub_C w hn.ne'
  suffices hi : Irreducible (X ^ n - C w) by
    simpa using (hm.irreducible_iff_irreducible_map_fraction_map (K := U)).mp hi
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hw.ne_zero).mpr hw.prime) ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact hw.prime.not_dvd_one
  · intro i hi
    rw [degree_X_pow_sub_C hn] at hi
    have h : i ≠ n := by rintro rfl; exact lt_irrefl _ hi
    simp [coeff_X_pow, h, coeff_C, Ideal.mem_span_singleton]
    split <;> simp
  · rw [degree_X_pow_sub_C hn]
    exact_mod_cast hn
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [coeff_sub, coeff_X_pow, Ne.symm hn.ne', if_false, coeff_C_zero,
      zero_sub, dvd_neg, pow_two]
    rintro ⟨a, ha⟩
    exact hw.prime.not_dvd_one ⟨a, mul_left_cancel₀ hw.ne_zero (by rw [mul_one, ← mul_assoc]; exact ha)⟩

variable {K T : Type} [Field K] [Field T] [Algebra K T] [IsGalois K T]
    (U : IntermediateField K T) [IsGalois K U]

lemma liftRoot {a : K} {n : ℕ} (hn : 0 < n)
    (hi : Irreducible (X ^ n - C (algebraMap K U a)))
    {x : T} (hx : x ^ n = algebraMap K T a) (g : U ≃ₐ[K] U) :
    ∃ f : T ≃ₐ[K] T, AlgEquiv.restrictNormalHom U f = g ∧ f x = x := by
  obtain ⟨f, hf⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := U) T g
  have he (y : T) (hy : y ^ n = algebraMap K T a) :
      aeval y (X ^ n - C (algebraMap K U a)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, hy, IsScalarTower.algebraMap_apply K U T a |>.symm, sub_self]
  have hm := minpoly.eq_of_irreducible_of_monic hi (he x hx) (monic_X_pow_sub_C _ hn.ne')
  have hy := he (f x) (by rw [← map_pow, hx, f.commutes])
  rw [hm] at hy
  obtain ⟨b, hb⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (R := U) x) hy
  refine ⟨f.trans (b.restrictScalars K), ?_, hb⟩
  rw [← hf]
  ext z
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply,
    AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    ← AlgEquiv.restrictNormalHom_apply U f z]
  exact b.commutes _


omit [IsGalois K T] in
lemma fixes {s : Set T} (f : T ≃ₐ[K] T) (h : ∀ x ∈ s, f x = x) :
    f ∈ (adjoin K s).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact adjoin_induction K (p := fun y _ => f y = y) h f.commutes
    (fun a b _ _ ha hb => by rw [map_add, ha, hb])
    (fun a _ ha => by rw [map_inv₀, ha])
    (fun a b _ _ ha hb => by rw [map_mul, ha, hb]) hx


lemma simultaneous {a : K} {p : ℕ} (hp : Nat.Prime p ∨ p = 0)
    (hi : ∀ n, 0 < n → Irreducible (X ^ n - C (algebraMap K U a)))
    (hs : ∀ n, TameDegree p n → (X ^ n - C (algebraMap K T a)).Splits) :
    ∃ f : (U ≃ₐ[K] U) → (T ≃ₐ[K] T),
      (∀ g, AlgEquiv.restrictNormalHom U (f g) = g) ∧
      ∀ n, TameDegree p n → ∃ x : T, x ^ n = algebraMap K T a ∧ ∀ g, f g x = x := by
  classical
  let D := {n // TameDegree p n}
  let S : Set ((U ≃ₐ[K] U) → (T ≃ₐ[K] T)) :=
    ⋂ g, {f | AlgEquiv.restrictNormalHom U (f g) = g}
  have hS : IsCompact S := by
    apply IsClosed.isCompact
    exact isClosed_iInter fun g => isClosed_eq
      ((InfiniteGalois.restrictNormalHom_continuous U).comp (continuous_apply g)) continuous_const
  let A (n : D) : Set ((U ≃ₐ[K] U) → (T ≃ₐ[K] T)) :=
    ⋃ x ∈ {x : T | x ^ n.val = algebraMap K T a},
      ⋂ g, {f | f g ∈ (adjoin K {x}).fixingSubgroup}
  have hc (n : D) : IsClosed (A n) := by
    have hf : {x : T | x ^ n.val = algebraMap K T a}.Finite := by
      simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot
        (monic_X_pow_sub_C (algebraMap K T a) n.property.1.ne').ne_zero
    exact hf.isClosed_biUnion fun x _ => isClosed_iInter fun g =>
      (InfiniteGalois.fixingSubgroup_isClosed (adjoin K {x})).preimage (continuous_apply g)
  have hfin (u : Finset D) : (S ∩ ⋂ i ∈ u, A i).Nonempty := by
    have hd : TameDegree p (∏ i ∈ u, i.val) := by
      induction u using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        refine ⟨by decide, ?_⟩
        rcases hp with h | rfl
        · exact h.not_dvd_one
        · decide
      | @insert i u hu ih =>
        rw [Finset.prod_insert hu]
        have hpos := Nat.mul_pos i.property.1 ih.1
        refine ⟨hpos, fun h => ?_⟩
        rcases hp with hpr | rfl
        · exact (hpr.dvd_mul.mp h).elim i.property.2 ih.2
        · exact hpos.ne' (zero_dvd_iff.mp h)
    obtain ⟨x, hx⟩ := (hs _ hd).exists_eval_eq_zero (by
      rw [degree_X_pow_sub_C hd.1]
      exact_mod_cast hd.1.ne')
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    choose f hf hfix using liftRoot U hd.1 (hi _ hd.1) hx
    refine ⟨f, Set.mem_iInter.mpr hf, Set.mem_iInter₂.mpr fun i hu => ?_⟩
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j : D => j.val) hu
    refine Set.mem_iUnion₂.mpr ⟨x ^ m, ?_, Set.mem_iInter.mpr fun g => fixes (f g) ?_⟩
    · change (x ^ m) ^ i.val = _
      rw [← pow_mul, mul_comm, ← hm, hx]
    · rintro y (rfl : y = x ^ m)
      rw [map_pow, hfix]
  obtain ⟨f, hf, hA⟩ := hS.inter_iInter_nonempty A hc hfin
  refine ⟨f, Set.mem_iInter.mp hf, fun n hn => ?_⟩
  obtain ⟨x, hx, hg⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hA ⟨n, hn⟩)
  exact ⟨x, hx, fun g => (IntermediateField.mem_fixingSubgroup_iff _ _).mp (Set.mem_iInter.mp hg g)
    x (subset_adjoin K {x} (Set.mem_singleton x))⟩

end OMA.Aux_mo_17846

open OMA.Aux_mo_17846 OMA.S_mo_17846 Polynomial IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_17846.main := by
  classical
  intro K T R _ _ _ _ U _ _ _ _ _ _ π ϖ hϖ hπ hsplit hunity hgen
  let p := ringChar (IsLocalRing.ResidueField R)
  have hi (n : ℕ) (hn : 0 < n) :
      Irreducible (X ^ n - C (algebraMap K U π)) := by
    rw [← hπ]
    exact eis hϖ hn
  obtain ⟨f, hf, hr⟩ := simultaneous U
    (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R) p) hi hsplit
  let S := {x : T | ∀ g, f g x = x}
  let L := adjoin K S
  let H := L.fixingSubgroup
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := T) U
  let q := r.comp H.subtype
  have hs : Function.Surjective q := by
    intro g
    exact ⟨⟨f g, fixes (f g) (fun _ hx => hx g)⟩, hf g⟩
  have ha : algebraMap K T π ≠ 0 := by
    apply (map_ne_zero_iff _ (algebraMap K T).injective).mpr
    intro h
    rw [h, map_zero] at hπ
    exact hϖ.ne_zero ((IsFractionRing.injective R U) (by rw [hπ, map_zero]))
  have hk (b : H) (hb : q b = 1) : b = 1 := by
    have hu : b.val ∈ U.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change r b.val = 1 at hb
      exact (AlgEquiv.restrictNormalHom_apply U b.val ⟨x, hx⟩).symm.trans
        (congrArg (fun e : U ≃ₐ[K] U => (e ⟨x, hx⟩ : T)) hb)
    apply Subtype.ext
    change b.val = 1
    rw [← Subgroup.mem_bot, ← IntermediateField.fixingSubgroup_top, ← hgen,
      IntermediateField.fixingSubgroup_sup]
    refine ⟨hu, fixes b.val ?_⟩
    rintro x ⟨n, hn, hx⟩
    obtain ⟨y, hy, hfy⟩ := hr n hn
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, zero_pow hn.1.ne'] at hy
      exact ha hy.symm
    have hby := (IntermediateField.mem_fixingSubgroup_iff L b.val).mp b.property y
      (subset_adjoin K S hfy)
    have hd := hunity (x / y) n hn (by rw [div_pow, hx, hy, div_self ha])
    have he := (IntermediateField.mem_fixingSubgroup_iff U b.val).mp hu _ hd
    rw [map_div₀, hby] at he
    exact (div_left_inj' hy0).mp he
  have hj : Function.Injective q := by
    intro b c h
    exact div_eq_one.mp (hk (b / c) (by rw [_root_.map_div, div_eq_one, h]))
  let e := MulEquiv.ofBijective q ⟨hj, hs⟩
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed L).isCompact
  have hc : Continuous e.toEquiv :=
    (InfiniteGalois.restrictNormalHom_continuous U).comp continuous_subtype_val
  refine ⟨H.subtype.comp e.symm.toMonoidHom,
    continuous_subtype_val.comp (Continuous.homeoOfEquivCompactToT2 hc).continuous_invFun, ?_⟩
  exact MonoidHom.ext fun g => e.apply_symm_apply g
