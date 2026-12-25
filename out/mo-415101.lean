import OMAStatements.S_mo_415101
import Mathlib
-- ID: mo-415101
-- UTC: 2026-12-25T14:23:59Z
-- SHA: 7578b50af7579f85e64afcbcd65c98b7393bf922
-- Model: GPT-6

open Polynomial OMA.S_mo_415101 RingTheory.Sequence

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_415101.main := by
  classical
  intro k _ h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · let R := Polynomial (Polynomial k)
    let A := AdjoinRoot (chart k)
    let p : R := X - C (-X)
    have hp : Prime p := prime_X_sub_C _
    have hi := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have hm : (chart k).Monic := monic_X_pow_add_C _ (by decide)
    have hd : (chart k).degree = ↑(3 : ℕ) := degree_X_pow_add_C (by decide) _
    have hf : (X ^ 3 + C (X ^ 3) : R) = p * (X ^ 2 - X * C X + C X ^ 2) := by
      simp only [p, map_neg, map_pow]
      ring
    have hir : Irreducible (chart k) := by
      apply irreducible_of_eisenstein_criterion hi _ _ _ _ hm.isPrimitive
      · rw [hm.leadingCoeff]
        exact fun h => hp.not_isUnit (isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp h))
      · intro n hn
        rw [hd, Nat.cast_lt] at hn
        interval_cases n
        · simpa only [chart, coeff_add, coeff_X_pow, coeff_C, if_true, if_false, show ¬ (0 : ℕ) = 3 by decide, zero_add, Ideal.mem_span_singleton] using
            (show p ∣ (X ^ 3 + C (X ^ 3) : R) from ⟨_, hf⟩)
        · norm_num [chart, coeff_X_pow, coeff_C, -map_add, -map_pow]
        · norm_num [chart, coeff_X_pow, coeff_C, -map_add, -map_pow]
      · rw [hd]; norm_num
      · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        simp only [chart, coeff_add, coeff_X_pow, coeff_C, if_false, if_true,
          show ¬ (0 : ℕ) = 3 by decide, zero_add]
        rw [hf, sq, mul_dvd_mul_iff_left hp.ne_zero]
        intro h
        obtain ⟨q,hq⟩ := h
        have hh := congrArg (eval (-X : Polynomial k)) hq
        rw [eval_mul] at hh
        simp [p] at hh
        have hn : (3 : Polynomial k) ≠ 0 := by
          intro h
          apply h3
          simpa using congrArg (evalRingHom (0 : k)) h
        apply mul_ne_zero hn (pow_ne_zero 2 X_ne_zero)
        linear_combination hh
    have : IsDomain A := AdjoinRoot.isDomain_of_prime hir.prime
    have : Module.Free R A := hm.free_adjoinRoot
    refine ⟨‹IsDomain A›, hm.free_adjoinRoot, ?_, ?_⟩
    · rw [(AdjoinRoot.powerBasis' hm).finrank]
      change (chart k).natDegree = 3
      exact natDegree_eq_of_degree_eq_some hd
    · have hp' : Prime (C X : R) := prime_C_iff.mpr prime_X
      have hw : IsWeaklyRegular R [(C X : R), X] := by
        rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
        refine ⟨fun _ _ h => mul_left_cancel₀ hp'.ne_zero h, ?_⟩
        apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
        intro x hx
        obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
        have h : (C X : R) ∣ X * x := ⟨b, hb.symm⟩
        have hn : ¬ (C X : R) ∣ X := fun hh =>
          not_isUnit_X (monic_X.C_dvd_iff_isUnit.mp hh)
        obtain ⟨z, hz⟩ := (hp'.dvd_or_dvd h).resolve_left hn
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, trivial, hz.symm⟩
      refine ⟨(isWeaklyRegular_map_algebraMap_iff A A _).mp (hw.of_flat (S := A)), ?_⟩
      apply Ne.symm
      apply ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R A).mp inferInstance).2
      let f : R →+* k := (evalRingHom 0).comp (evalRingHom 0)
      have hl : Ideal.ofList [(C X : R), X] ≤ RingHom.ker f := by
        apply Ideal.span_le.mpr
        intro r hr
        simp at hr
        rcases hr with rfl | rfl <;> simp [RingHom.mem_ker, f]
      exact fun he => one_ne_zero ((map_one f).symm.trans (show f 1 = 0 from hl (by rw [he]; trivial)))
  · intro x y z
    simp [h3]
  · intro x y z w s t h
    simp only [mul_zero, add_zero, mul_one, and_true]
    linear_combination s^3 * h
  · have pair : ∀ a b : Polynomial k, a ^ 3 + b ^ 3 = 0 → ∃ t : k, b = C t * a := by
      intro a b h
      have ha : a ^ 3 = -b ^ 3 := eq_neg_of_add_eq_zero_left h
      have hab : Associated a b := by
        apply associated_of_dvd_dvd
        · apply (IsIntegrallyClosed.pow_dvd_pow_iff (n := 3) (by decide)).mp
          rw [ha]; simp
        · apply (IsIntegrallyClosed.pow_dvd_pow_iff (n := 3) (by decide)).mp
          rw [ha]; simp
      obtain ⟨u, hu⟩ := hab
      obtain ⟨t, _, ht⟩ := Polynomial.isUnit_iff.mp u.isUnit
      exact ⟨t, by rw [ht, mul_comm, hu]⟩
    have curves : ∀ a b c : Polynomial k, a ^ 3 + b ^ 3 + c ^ 3 = 0 →
        ∃ (g : Polynomial k) (u v w : k), a = C u * g ∧ b = C v * g ∧ c = C w * g := by
      intro a b c h
      by_cases ha : a = 0
      · subst a
        obtain ⟨t,ht⟩ := pair b c (by simpa using h)
        exact ⟨b,0,1,t,by simp,by simp,ht⟩
      by_cases hb : b = 0
      · subst b
        obtain ⟨t,ht⟩ := pair a c (by simpa using h)
        exact ⟨a,1,0,t,by simp,by simp,ht⟩
      by_cases hc : c = 0
      · subst c
        obtain ⟨t,ht⟩ := pair a b (by simpa using h)
        exact ⟨a,1,t,0,by simp,ht,by simp⟩
      obtain ⟨g,x,y,z,⟨hx,hy,hz⟩,ux,uy,uz⟩ :=
        fermatLastTheoremWith'_polynomial (k := k) (n := 3) le_rfl (by simpa using h3)
          a b (-c) ha hb (neg_ne_zero.mpr hc) (by linear_combination h)
      obtain ⟨u,_,rfl⟩ := Polynomial.isUnit_iff.mp ux
      obtain ⟨v,_,rfl⟩ := Polynomial.isUnit_iff.mp uy
      obtain ⟨w,_,rfl⟩ := Polynomial.isUnit_iff.mp uz
      exact ⟨g,u,v,-w,hx,hy,by rw [map_neg,neg_mul,← hz,neg_neg]⟩
    refine ⟨curves, ?_⟩
    rintro ⟨a,b,c,s,t,l,m,h,hl,hm,_,hb,_,ha,hbt,_⟩
    obtain ⟨g,u,v,w,rfl,rfl,rfl⟩ := curves a b c h
    simp only [eval_mul, eval_C] at hb ha hbt
    rcases mul_eq_zero.mp hbt with hv | hg
    · simp [hv,hl] at hb
    · exact hm (by rw [← ha, hg, mul_zero])

