import OMAStatements.S_mo_410441
import Mathlib
-- ID: mo-410441
-- UTC: 2026-12-25T17:42:40Z
-- SHA: f2e7a55b731185d4c6585ba6babecffceb5b7730
-- Model: GPT-6

open OMA.S_mo_410441

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_410441.main := by
  classical
  constructor
  · intro K L _ _ _ _ _ χ ψ hχ hψ he
    obtain ⟨E, hE, hχ⟩ := hχ
    obtain ⟨D, hD, hψ⟩ := hψ
    let T := E ⊔ D
    have : FiniteDimensional K T := IntermediateField.finiteDimensional_sup E D
    have : Finite T := Module.finite_of_finite K
    apply MonoidHom.ext
    intro σ
    obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K T).2
      (σ.restrictNormal T)
    let τ := FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ i.val
    have hf : ∀ x ∈ T, (τ⁻¹ * σ) x = x := by
      intro x hx
      have hh := σ.restrictNormal_commutes T (⟨x,hx⟩ : T)
      change FiniteField.frobeniusAlgEquivOfAlgebraic K T ^ i.val = _ at hi
      rw [← hi, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        map_pow] at hh
      change τ.symm (σ x) = x
      apply τ.symm_apply_eq.mpr
      unfold τ
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
      exact hh.symm
    have h := hχ _ (fun x hx => hf x ((show E ≤ T from le_sup_left) hx))
    have g := hψ _ (fun x hx => hf x ((show D ≤ T from le_sup_right) hx))
    simp only [map_mul, map_inv, inv_mul_eq_one, τ, map_pow, he] at h g
    exact h.symm.trans g
  have act : ∀ n a : ℕ, 0 < n → a.Coprime n → ∃ φ : MulAut Mu,
      ∀ ζ : Mu, ζ ^ n = 1 → φ ζ = ζ ^ a := by
    intro n a hn ha
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n
    have hnrm : Normal ℚ (AlgebraicClosure ℚ) := by
      have aux : ∀ A : Algebra ℚ (AlgebraicClosure ℚ), @Normal ℚ (AlgebraicClosure ℚ) _ _ A := by
        intro A
        rw [Subsingleton.elim A (AlgebraicClosure.instAlgebra ℚ)]
        infer_instance
      exact aux _
    obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root (K := ℚ) (x := z)
      (Algebra.IsAlgebraic.isAlgebraic (z ^ a)) (by
        rw [← Polynomial.cyclotomic_eq_minpoly_rat (hz.pow_of_coprime a ha) hn,
          Polynomial.cyclotomic_eq_minpoly_rat hz hn, minpoly.aeval])
    let e := Units.mapEquiv σ.toRingEquiv.toMulEquiv
    refine ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr e.map_torsion), ?_⟩
    intro x hx
    apply Subtype.ext
    apply Units.ext
    change σ (x.val.val) = ((x.val ^ a : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)
    have h : x.val.val ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg (fun t : Mu => t.val.val) hx
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one h
    rw [Units.val_pow_eq_pow_val, ← hi, map_pow, hσ, pow_right_comm]
  refine ⟨act, ?_⟩
  have pick (p : ℕ) (hp : p.Prime) (hm : p ≡ 3 [MOD 4]) :
      ∃ χ : MulAut Mu →* ℤˣ,
      (∀ φ : MulAut Mu, (∀ x : Mu, x ^ p = 1 → φ x = x) → χ φ = 1) ∧
      (∀ φ : MulAut Mu, (∀ x : Mu, x ^ p = 1 → φ x = x⁻¹) → χ φ = -1) := by
    have : NeZero p := ⟨hp.ne_zero⟩
    let X := {x : Mu // x ^ p = 1}
    let b : X ≃ rootsOfUnity p (AlgebraicClosure ℚ) :=
      { toFun := fun x => ⟨x.val.val, (mem_rootsOfUnity ..).mpr
          (congrArg (fun t : Mu => t.val) x.property)⟩
        invFun := fun x => ⟨⟨x.val, (CommGroup.mem_torsion _).mpr
          (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.pos,(mem_rootsOfUnity ..).mp x.property⟩)⟩,
          Subtype.ext ((mem_rootsOfUnity ..).mp x.property)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let := Fintype.ofFinite (rootsOfUnity p (AlgebraicClosure ℚ))
    let : Fintype X := Fintype.ofEquiv _ b.symm
    have card : Fintype.card X = p := by
      obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) p
      rw [← Nat.card_eq_fintype_card, Nat.card_congr b, hz.card_rootsOfUnity]
    let r : MulAut Mu →* Equiv.Perm X :=
      { toFun := fun φ =>
          { toFun := fun x => ⟨φ x.val, by rw [← map_pow, x.property, map_one]⟩
            invFun := fun x => ⟨φ.symm x.val, by rw [← map_pow, x.property, map_one]⟩
            left_inv := fun x => Subtype.ext (φ.symm_apply_apply _)
            right_inv := fun x => Subtype.ext (φ.apply_symm_apply _) }
        map_one' := by ext x; rfl
        map_mul' := by intros; ext x; rfl }
    refine ⟨Equiv.Perm.sign.comp r, ?_, ?_⟩
    · intro φ h
      have e : r φ = 1 := Equiv.ext fun x => Subtype.ext (h _ x.property)
      rw [MonoidHom.comp_apply, e, map_one]
    · intro φ h
      have hv (x : X) : (r φ x).val = x.val⁻¹ := h _ x.property
      have sq : r φ ^ 2 = 1 := by
        rw [pow_two]
        apply Equiv.ext
        intro x
        apply Subtype.ext
        change (r φ (r φ x)).val = x.val
        rw [hv,hv, inv_inv]
      have fix : Fintype.card (Function.fixedPoints (r φ)) = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨⟨⟨1,one_pow _⟩, Subtype.ext (map_one φ)⟩, ?_⟩
        rintro ⟨x,hx⟩
        apply Subtype.ext
        apply Subtype.ext
        change x.val = 1
        have h2 : x.val ^ 2 = 1 := by
          have hh := hv x
          rw [show r φ x = x from hx] at hh
          rw [pow_two, show x.val * x.val = x.val⁻¹ * x.val from congrArg (· * x.val) hh, inv_mul_cancel]
        have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one x.property)
          (orderOf_dvd_of_pow_eq_one h2)
        have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
          change p % 4 = 3 at hm
          exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
        rw [hc.gcd_eq_one] at hd
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
      rw [MonoidHom.comp_apply, Equiv.Perm.sign_of_pow_two_eq_one sq, card, fix]
      apply Odd.neg_one_pow
      change p % 4 = 3 at hm
      exact ⟨p / 4, by omega⟩
  let C := {χ : MulAut Mu →* ℤˣ | FiniteLevelMu χ}
  have inf : C.Infinite := by
    intro fin
    let := fin.fintype
    have hc (x : C) : FiniteLevelMu x.val := x.property
    unfold FiniteLevelMu at hc
    choose N hn hN using hc
    let n := ∏ x : C, N x
    have hn' : 0 < n := Finset.prod_pos fun i _ => hn i
    obtain ⟨p,hp',hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq n
      (q := 4) (a := 3) (by decide) (by decide)
    obtain ⟨χ,hχ,gχ⟩ := pick p hp hm
    have co : p.Coprime n := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn' hp')
    obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder co (p-1) 1
    have hpa : a.Coprime p := by
      have u : p.Coprime (p-1) := (Nat.coprime_self_sub_right hp.pos).mpr (by simp)
      exact ha.gcd_eq.trans u.symm.gcd_eq_one
    have hna : a.Coprime n := ha'.gcd_eq.trans (by simp)
    obtain ⟨φ,hφ⟩ := act (p*n) a (Nat.mul_pos hp.pos hn') (hpa.mul_right hna)
    let x : C := ⟨χ,p,hp.pos,hχ⟩
    have h1 : χ φ = 1 := by
      apply hN x φ
      intro z hz
      have hd : N x ∣ n := Finset.dvd_prod_of_mem N (Finset.mem_univ x)
      have zn : z ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hz).trans hd)
      rw [hφ _ (by rw [Nat.mul_comm, pow_mul, zn, one_pow]), pow_eq_pow_of_modEq ha' zn, pow_one]
    have h2 : χ φ = -1 := by
      apply gχ
      intro z hz
      rw [hφ _ (by rw [pow_mul, hz, one_pow]), pow_eq_pow_of_modEq ha hz]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, hz]
    exact (by decide : (1 : ℤˣ) ≠ -1) (h1.symm.trans h2)
  refine ⟨inf, ?_⟩
  intro S
  let f := fun χ : MulAut Mu →* ℤˣ => fun φ : S => χ φ.val
  obtain ⟨χ,hχ,ψ,hψ,hne,he⟩ := inf.exists_ne_map_eq_of_mapsTo
    (f := f) (Set.mapsTo_univ _ _) (Set.finite_univ)
  obtain ⟨n,hn,gn⟩ := hχ
  obtain ⟨m,hm,gm⟩ := hψ
  refine ⟨χ / ψ, ⟨n*m,Nat.mul_pos hn hm,?_⟩, div_ne_one.mpr hne, ?_⟩
  · intro φ h
    rw [MonoidHom.div_apply, gn φ (fun z hz => h z (by rw [pow_mul, hz, one_pow])),
      gm φ (fun z hz => h z (by rw [Nat.mul_comm, pow_mul, hz, one_pow])), div_one]
  · intro φ hφ
    exact div_eq_one.mpr (congrFun he ⟨φ,hφ⟩)
