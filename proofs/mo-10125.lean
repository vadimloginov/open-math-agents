import OMAStatements.S_mo_10125
import Mathlib

-- Problem: mo-10125
-- Upstream: https://mathoverflow.net/questions/10125
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux10125

open TrivSqZeroExt in
theorem key (D M : Type) [CommRing D] [IsLocalRing D] [AddCommGroup M] [Module D M]
    [Module Dᵐᵒᵖ M] [IsCentralScalar D M] (y : D) (hy : ¬ IsUnit y)
    (hdiv : ∀ (n : ℕ) (k : M), ∃ k' : M, y ^ n • k' = k) (k0 : M) (hk0 : k0 ≠ 0) :
    IsLocalRing (TrivSqZeroExt D M) ∧
      ∃ f g : TrivSqZeroExt D M →+* TrivSqZeroExt D M, IsLocalHom f ∧ IsLocalHom g ∧ f ≠ g ∧
        ∀ (R : Type) [CommRing R] (p : TrivSqZeroExt D M →+* R),
          OMA.S_mo_10125.affinePoint p → p.comp f = p.comp g := by
  refine ⟨?_, RingHom.id _, (inlHom D M).comp (fstHom D D M).toRingHom, ?_, ?_, ?_, ?_⟩
  · refine IsLocalRing.of_nonunits_add ?_
    intro a b ha hb
    simp only [mem_nonunits_iff, isUnit_iff_isUnit_fst, fst_add] at ha hb ⊢
    exact IsLocalRing.nonunits_add ha hb
  · exact ⟨fun a h => h⟩
  · refine ⟨fun a h => ?_⟩
    have h' : IsUnit (inl (fst a) : TrivSqZeroExt D M) := h
    rw [isUnit_iff_isUnit_fst] at h' ⊢
    simpa using h'
  · intro h
    have := congrArg (fun φ : TrivSqZeroExt D M →+* TrivSqZeroExt D M => snd (φ (inr k0))) h
    simp at this
    exact hk0 this
  · intro R _ p hp
    have hz : ∀ k : M, p (inr k) = 0 := by
      intro k
      have hny : ¬ IsUnit (inl y : TrivSqZeroExt D M) := by
        rw [isUnit_iff_isUnit_fst]; simpa using hy
      obtain ⟨n, hn⟩ := hp _ hny
      obtain ⟨k', rfl⟩ := hdiv n k
      have e : (inl (y ^ n) : TrivSqZeroExt D M) = inl y ^ n := map_pow (inlHom D M) y n
      rw [← inl_mul_inr, map_mul, e, map_pow, hn, zero_mul]
    refine RingHom.ext fun b => ?_
    have hb : b = inl b.fst + inr b.snd := (inl_fst_add_inr_snd_eq b).symm
    have h1 : p b = p (inl b.fst) := by
      conv_lhs => rw [hb]
      rw [map_add, hz, add_zero]
    simpa using h1

end OMA.Aux10125

theorem OMA.solution : type_of% @OMA.S_mo_10125.main := by
  let m1 : Module (ℤ_[2])ᵐᵒᵖ ℚ_[2] :=
    Module.compHom ℚ_[2] ((RingHom.id ℤ_[2]).fromOpposite (fun a b => mul_comm a b))
  have : IsCentralScalar ℤ_[2] ℚ_[2] := ⟨fun a b => rfl⟩
  have h := OMA.Aux10125.key ℤ_[2] ℚ_[2] (2 : ℤ_[2])
    (by
      rw [PadicInt.not_isUnit_iff]
      have e : (((2 : ℕ) : ℤ_[2])) = 2 := by norm_num
      rw [← e, PadicInt.norm_p]
      norm_num)
    (by
      intro n k
      refine ⟨k / (2 : ℚ_[2]) ^ n, ?_⟩
      rw [Algebra.smul_def]
      have : ((2 : ℚ_[2]) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
      simp
      field_simp
      have e2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
        first | exact PadicInt.coe_ofNat 2 | norm_cast
      rw [e2, mul_comm])
    1 one_ne_zero
  exact ⟨_, _, inferInstance, inferInstance, h.1, h.1, h.2⟩
