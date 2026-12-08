import OMAStatements.S_mo_327864
import Mathlib

-- Problem: mo-327864
-- Upstream: https://mathoverflow.net/questions/327864
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux327864

open Finset

variable {p : ℕ} [Fact p.Prime]

noncomputable def χc (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma χc_apply (a : ZMod p) : χc p a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := by
  simp [χc, MulChar.ringHomComp_apply]

lemma hF (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact hp2

lemma sum_sq_eq (hp2 : p ≠ 2) (f : ZMod p → ℂ) :
    ∑ x : ZMod p, f (x ^ 2) = ∑ y : ZMod p, (χc p y + 1) * f y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x : ZMod p => x ^ 2) (fun x => f (x ^ 2))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := quadraticChar_card_sqrts (hF hp2) y
  rw [Finset.sum_congr rfl (g := fun _ => f y) (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h2 : (((Finset.univ.filter fun x : ZMod p => x ^ 2 = y).card : ℕ) : ℤ) =
      quadraticChar (ZMod p) y + 1 := by
    rw [← h]; congr 2; ext; simp
  have h3 := congrArg (Int.cast : ℤ → ℂ) h2
  push_cast at h3
  rw [h3, χc_apply]

lemma χc_ne_one (hp2 : p ≠ 2) : χc p ≠ 1 := by
  unfold χc; exact (MulChar.ringHomComp_ne_one_iff (Int.cast_injective)).mpr (quadraticChar_ne_one (hF hp2))

lemma χc_quad : (χc p).IsQuadratic := by
  unfold χc; exact (quadraticChar_isQuadratic _).comp _

lemma sum_quad (hp2 : p ≠ 2) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) {b : ZMod p}
    (hb : b ≠ 0) : ∑ x : ZMod p, ψ (b * x ^ 2) = χc p b * gaussSum (χc p) ψ := by
  rw [sum_sq_eq hp2 (fun y => ψ (b * y))]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ y : ZMod p, ψ (b * y) = 0 := by
    have := AddChar.sum_eq_zero_of_ne_one (hψ hb)
    simpa [AddChar.mulShift_apply] using this
  rw [h0, add_zero]
  have h1 : ∑ y : ZMod p, χc p y * ψ (b * y) = gaussSum (χc p) (ψ.mulShift b) := by
    simp [gaussSum, AddChar.mulShift_apply]
  rw [h1]
  have := gaussSum_mulShift_eq (χc p) ψ (Units.mk0 b hb)
  simp only [Units.val_mk0] at this
  rw [this, χc_quad.inv]

lemma complete_sq (hp2 : p ≠ 2) (ψ : AddChar (ZMod p) ℂ) {b : ZMod p} (hb : b ≠ 0) (j : ZMod p) :
    ∑ x : ZMod p, ψ (b * x ^ 2 + x * j) =
      ψ (-(b * (j * (2 * b)⁻¹) ^ 2)) * ∑ x : ZMod p, ψ (b * x ^ 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (hF hp2)
  have hc : 2 * b * (j * (2 * b)⁻¹) = j := by
    field_simp
  rw [Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (j * (2 * b)⁻¹))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Equiv.coe_addRight]
  linear_combination (-x) * hc

lemma sum_fin (g : ZMod p → ℂ) : ∑ i : Fin p, g ((i : ℕ) : ZMod p) = ∑ x, g x := by
  have hinj : Function.Injective (fun i : Fin p => ((i : ℕ) : ZMod p)) := by
    intro i j h
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this
    exact Fin.ext this
  exact Fintype.sum_bijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simp [ZMod.card]⟩) _ _ (fun _ => rfl)

end OMA.Aux327864

open OMA.Aux327864 in
theorem OMA.solution : type_of% @OMA.S_mo_327864.main := by
  intro p hp hp4 n hn
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζdef
  let ψ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  have hψn : ∀ k : ℕ, ψ (k : ZMod p) = ζ ^ k := fun k => AddChar.zmodChar_apply' _ _
  have hψu : ∀ a, star (ψ a) * ψ a = 1 := by
    intro a
    have hn1 : ‖ψ a‖ = 1 := by
      show ‖ζ ^ a.val‖ = 1
      rw [norm_pow, hζ.norm'_eq_one hp.ne_zero, one_pow]
    rw [Complex.star_def, Complex.conj_mul', hn1]; simp
  have hψp : ∀ a, ψ a ^ p = 1 := by
    intro a
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  set G := gaussSum (χc p) ψ with hGdef
  have hm1 : quadraticChar (ZMod p) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card]; omega))
  have hG : G ^ 2 = ((Real.sqrt p : ℝ) : ℂ) ^ 2 := by
    have hc1 : (χc p) (-1) = 1 := by rw [χc_apply, hm1]; simp
    have h1 := gaussSum_sq (χ := χc p) (χc_ne_one hp2) χc_quad hψ
    rw [hc1, one_mul, ZMod.card] at h1
    rw [hGdef, h1, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  obtain ⟨b, hb0, hb⟩ : ∃ b : ZMod p, b ≠ 0 ∧
      ∑ x : ZMod p, ψ (b * x ^ 2) = ((Real.sqrt p : ℝ) : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hG with h | h
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [sum_quad hp2 hψ one_ne_zero, MulChar.map_one, one_mul, ← hGdef, h]
    · obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (hF hp2)
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha
      refine ⟨a, ha0, ?_⟩
      rw [sum_quad hp2 hψ ha0, ← hGdef, h]
      rw [χc_apply, ha]; simp
  have hsq : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; exact_mod_cast hp.pos
  refine ⟨fun i => ψ (b * ((i : ℕ) : ZMod p) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ), ?_, ?_, ?_⟩
  · intro i
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [mul_comm, hψu, one_smul]
  · intro i
    rw [smul_pow, hψp, one_pow, one_smul]
  · intro j
    have hterm : ∀ i : Fin p, ζ ^ ((i : ℕ) * (j : ℕ)) •
        ψ (b * ((i : ℕ) : ZMod p) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        ψ (b * ((i : ℕ) : ZMod p) ^ 2 + ((i : ℕ) : ZMod p) * ((j : ℕ) : ZMod p)) • 1 := by
      intro i
      rw [smul_smul, AddChar.map_add_eq_mul, ← hψn, Nat.cast_mul, mul_comm]
    simp only [hterm]
    rw [← Finset.sum_smul, sum_fin (fun x => ψ (b * x ^ 2 + x * ((j : ℕ) : ZMod p))),
      complete_sq hp2 ψ hb0, hb, ← smul_assoc, Complex.real_smul, Complex.ofReal_inv,
      mul_left_comm, inv_mul_cancel₀ hsq, mul_one, smul_pow, hψp, one_pow, one_smul]
