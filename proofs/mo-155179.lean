import OMAStatements.S_mo_155179
import Mathlib

-- Problem: mo-155179
-- Upstream: https://mathoverflow.net/questions/155179
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux155179

lemma exists_psi {A : Type} [AddCommGroup A] (x : A) (n : ℕ) (hn : 0 < n)
    (hx : addOrderOf x = n) (h : ∀ a : A, n • a = 0) : ∃ ψ : A →+ ZMod n, ψ x = 1 := by
  obtain ⟨φ, hφ⟩ := CharacterModule.dual_surjective_of_injective (ℤ ∙ x).subtype
    (Submodule.injective_subtype _) (CharacterModule.ofSpanSingleton x)
  have hφx : φ x = (((n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
    have := congrArg (fun c => c ⟨x, Submodule.mem_span_singleton_self x⟩) hφ
    simp only [CharacterModule.dual_apply] at this
    erw [this, CharacterModule.ofSpanSingleton, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      CharacterModule.intSpanEquivQuotAddOrderOf_apply_self, Submodule.liftQSpanSingleton_apply,
      AddMonoidHom.coe_toIntLinearMap, CharacterModule.int.divByNat,
      LinearMap.toSpanSingleton_apply_one]
    rw [if_neg (by omega), hx]
  let ι : ZMod n →+ AddCircle (1 : ℚ) :=
    ZMod.lift n ⟨CharacterModule.int.divByNat n, CharacterModule.int.divByNat_self n⟩
  have hιc : ∀ i : ℤ, ι i = (((i : ℚ) * (n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
    intro i
    simp [ι, ZMod.lift_coe]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro j hj
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
    rw [hιc, AddCircle.coe_eq_zero_iff] at hj
    obtain ⟨k, hk⟩ := hj
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨k, ?_⟩
    have : (i : ℚ) = (n : ℚ) * k := by
      rw [zsmul_one] at hk
      field_simp at hk
      linarith
    exact_mod_cast this
  have hrange : ∀ a, φ a ∈ ι.range := by
    intro a
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (φ a)
    have h0 : n • φ a = 0 := by rw [← map_nsmul, h, map_zero]
    rw [← hq] at h0 ⊢
    rw [← QuotientAddGroup.mk_nsmul] at h0
    have h0' : ((n • q : ℚ) : AddCircle (1 : ℚ)) = 0 := h0
    rw [AddCircle.coe_eq_zero_iff] at h0'
    obtain ⟨k, hk⟩ := h0'
    refine ⟨(k : ZMod n), ?_⟩
    rw [hιc]
    congr 1
    rw [zsmul_one, nsmul_eq_mul] at hk
    rw [hk]
    field_simp
  let ψ : A →+ ZMod n := (AddMonoidHom.ofInjective hιinj).symm.toAddMonoidHom.comp
    ((φ : A →+ AddCircle (1 : ℚ)).codRestrict ι.range hrange)
  refine ⟨ψ, ?_⟩
  apply (AddMonoidHom.ofInjective hιinj).injective
  apply Subtype.ext
  simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, AddMonoidHom.ofInjective_apply]
  show φ x = ι 1
  have h1 : ι 1 = ι ((1 : ℤ) : ZMod n) := by rw [Int.cast_one]
  rw [hφx, h1, hιc]
  simp

end OMA.Aux155179

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  intro A _ x hpos
  constructor
  · rintro ⟨m, _, _, h3, h4, _⟩
    have hk : ∀ a : A, ∀ k : ℕ, m (k • x) a = k • a := by
      intro a k
      let f : A →+ A := AddMonoidHom.mk' (fun u => m u a) (fun u v => h3 u v a)
      have : f (k • x) = k • f x := map_nsmul f k x
      simpa [f, h4] using this
    have hn : ∀ a : A, addOrderOf x • a = 0 := by
      intro a
      rw [← hk, addOrderOf_nsmul_eq_zero]
      simpa using hk a 0
    exact Nat.dvd_antisymm (AddMonoid.addOrder_dvd_exponent x)
      (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hn)
  · intro he
    have h : ∀ a : A, addOrderOf x • a = 0 := fun a => he ▸ AddMonoid.exponent_nsmul_eq_zero a
    obtain ⟨ψ, hψx⟩ := OMA.Aux155179.exists_psi x (addOrderOf x) hpos rfl h
    have : NeZero (addOrderOf x) := ⟨hpos.ne'⟩
    let _ := AddCommGroup.zmodModule h
    have hψs : ∀ (c : ZMod (addOrderOf x)) (y : A), ψ (c • y) = c * ψ y := fun c y =>
      ZMod.map_smul ψ c y
    refine ⟨fun a b => ψ a • b + ψ b • a - (ψ a * ψ b) • x, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      simp only [map_add, map_sub, hψs, hψx]
      module
    · intro a b c
      simp only [map_add]
      module
    · intro a b c
      simp only [map_add]
      module
    · intro a
      simp only [hψx]
      module
    · intro a
      simp only [hψx]
      module
