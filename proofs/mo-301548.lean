import OMAStatements.S_mo_301548
import Mathlib

-- Problem: mo-301548
-- Upstream: https://mathoverflow.net/questions/301548
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux301548
open OMA.S_mo_301548

section Gen
variable {k : Type} [Field k] {R : Type} [Ring R] [Algebra k R]


lemma two_smul_zero [CharP k 2] (v : R) : (2:k) • v = 0 := by
  rw [CharTwo.two_eq_zero, zero_smul]

lemma L1 [CharP k 2] (z : R) (A u : k) (hz : z * z + z = (algebraMap k R) A) :
    (z + (algebraMap k R) u) * (z + (algebraMap k R) u) + (z + (algebraMap k R) u) = (algebraMap k R) (A + (u ^ 2 + u)) := by
  simp only [Algebra.algebraMap_eq_smul_one] at hz ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  linear_combination (norm := module) hz + u • two_smul_zero (k := k) z

lemma L2 (z y : R) (u : k) (hc : z * y = y * z + y) :
    (z + (algebraMap k R) u) * y = y * (z + (algebraMap k R) u) + y := by
  simp only [Algebra.algebraMap_eq_smul_one] at hc ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hc]; abel

lemma L5 (z : R) (A α β γ δ : k) (hz : z * z + z = (algebraMap k R) A) :
    ((algebraMap k R) γ + (algebraMap k R) δ * z) * ((algebraMap k R) α + (algebraMap k R) β * z) =
      (algebraMap k R) (γ * α + δ * β * A) + (algebraMap k R) (γ * β + δ * α - δ * β) * z := by
  simp only [Algebra.algebraMap_eq_smul_one] at hz ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  linear_combination (norm := module) (δ * β) • hz

lemma L3 [CharP k 2] (z y : R) (A B α β : k) (hz : z * z + z = (algebraMap k R) A) (hy : y * y = (algebraMap k R) B)
    (hc : z * y = y * z + y) :
    (((algebraMap k R) α + (algebraMap k R) β * z) * y) * (((algebraMap k R) α + (algebraMap k R) β * z) * y) =
      (algebraMap k R) ((α ^ 2 + α * β + A * β ^ 2) * B) := by
  have hyP : y * ((algebraMap k R) α + (algebraMap k R) β * z) = ((algebraMap k R) (α + β) + (algebraMap k R) β * z) * y := by
    have hc' : y * z = z * y + y := by
      rw [hc]; linear_combination (norm := module) (-1 : k) • two_smul_zero (k := k) y
    simp only [Algebra.algebraMap_eq_smul_one] at hc' ⊢
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [hc']
    linear_combination (norm := module) (0 : k) • hc'
  calc (((algebraMap k R) α + (algebraMap k R) β * z) * y) * (((algebraMap k R) α + (algebraMap k R) β * z) * y)
      = ((algebraMap k R) α + (algebraMap k R) β * z) * ((y * ((algebraMap k R) α + (algebraMap k R) β * z)) * y) := by simp only [mul_assoc]
    _ = (((algebraMap k R) α + (algebraMap k R) β * z) * ((algebraMap k R) (α + β) + (algebraMap k R) β * z)) * (y * y) := by
        rw [hyP]; simp only [mul_assoc]
    _ = (algebraMap k R) ((α ^ 2 + α * β + A * β ^ 2) * B) := by
        rw [L5 z A (α + β) β α β hz, hy]
        have h0 : α * β + β * (α + β) - β * β = 0 := by
          linear_combination (α * β) * CharTwo.two_eq_zero (R := k)
        rw [h0, map_zero, zero_mul, add_zero, ← map_mul]
        congr 1; ring

lemma L4 (z y : R) (α β : k) (hc : z * y = y * z + y) :
    z * (((algebraMap k R) α + (algebraMap k R) β * z) * y) =
      (((algebraMap k R) α + (algebraMap k R) β * z) * y) * z + ((algebraMap k R) α + (algebraMap k R) β * z) * y := by
  have hzP : z * ((algebraMap k R) α + (algebraMap k R) β * z) = ((algebraMap k R) α + (algebraMap k R) β * z) * z := by
    have hcm : ∀ c : k, z * (algebraMap k R) c = (algebraMap k R) c * z := fun c => (Algebra.commutes c z).symm
    simp only [mul_add, add_mul, ← mul_assoc, hcm]
  rw [← mul_assoc, hzP, mul_assoc, hc, mul_add, mul_assoc]

end Gen

section Q
variable {k : Type} [Field k]

abbrev gx (a b : k) : Quat k a b := RingQuot.mkAlgHom k (Rel k a b) (FreeAlgebra.ι k 0)
abbrev gy (a b : k) : Quat k a b := RingQuot.mkAlgHom k (Rel k a b) (FreeAlgebra.ι k 1)

lemma gx_rel (a b : k) : gx a b * gx a b + gx a b = algebraMap k _ a := by
  have := RingQuot.mkAlgHom_rel k (Rel.sqx (k := k) (a := a) (b := b))
  simpa using this

lemma gy_rel (a b : k) : gy a b * gy a b = algebraMap k _ b := by
  have := RingQuot.mkAlgHom_rel k (Rel.sqy (k := k) (a := a) (b := b))
  simpa using this

lemma gc_rel (a b : k) : gx a b * gy a b = gy a b * gx a b + gy a b := by
  have := RingQuot.mkAlgHom_rel k (Rel.comm (k := k) (a := a) (b := b))
  simpa using this

variable {R : Type} [Ring R] [Algebra k R]

noncomputable def liftQ (a b : k) (x y : R) (h1 : x * x + x = algebraMap k R a)
    (h2 : y * y = algebraMap k R b) (h3 : x * y = y * x + y) : Quat k a b →ₐ[k] R :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k ![x, y], by
    rintro _ _ (_|_|_) <;> simp [h1, h2, h3]⟩

lemma liftQ_x (a b : k) (x y : R) h1 h2 h3 : liftQ a b x y h1 h2 h3 (gx a b) = x := by
  simp [liftQ]

lemma liftQ_y (a b : k) (x y : R) h1 h2 h3 : liftQ a b x y h1 h2 h3 (gy a b) = y := by
  simp [liftQ]

lemma extQ (a b : k) (f g : Quat k a b →ₐ[k] R) (hx : f (gx a b) = g (gx a b))
    (hy : f (gy a b) = g (gy a b)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact hx
  · exact hy

end Q

end OMA.Aux301548

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro k _ _ a b a' b' u p q _ _ ha hN hb
  have h2k : (2 : k) = 0 := CharTwo.two_eq_zero
  have huu : ∀ {R : Type} [Ring R] [Algebra k R], algebraMap k R u + algebraMap k R u = 0 := by
    intro R _ _
    rw [← map_add, CharTwo.add_self_eq_zero (R := k), map_zero]
  obtain ⟨c, hc⟩ : ∃ c : k, c * (p ^ 2 + p * q + a' * q ^ 2) = 1 := ⟨_, inv_mul_cancel₀ hN⟩
  obtain ⟨α, hα⟩ : ∃ α : k, α = c * (p + q) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : k, β = c * q := ⟨_, rfl⟩
  -- forward generators
  obtain ⟨X, hX⟩ : ∃ X, X = OMA.Aux301548.gx a' b' + algebraMap k _ u := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (algebraMap k _ p + algebraMap k _ q * OMA.Aux301548.gx a' b') *
      OMA.Aux301548.gy a' b' := ⟨_, rfl⟩
  have h1 : X * X + X = algebraMap k _ a := by
    rw [hX, ha]; exact OMA.Aux301548.L1 _ _ _ (OMA.Aux301548.gx_rel _ _)
  have h2 : Y * Y = algebraMap k _ b := by
    rw [hY, OMA.Aux301548.L3 _ _ a' b' p q (OMA.Aux301548.gx_rel _ _)
      (OMA.Aux301548.gy_rel _ _) (OMA.Aux301548.gc_rel _ _), hb]
  have h3 : X * Y = Y * X + Y := by
    rw [hX]
    apply OMA.Aux301548.L2
    rw [hY]
    exact OMA.Aux301548.L4 _ _ _ _ (OMA.Aux301548.gc_rel _ _)
  -- backward generators
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = OMA.Aux301548.gx a b + algebraMap k _ u := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (algebraMap k _ α + algebraMap k _ β * Z) *
      OMA.Aux301548.gy a b := ⟨_, rfl⟩
  have g1 : Z * Z + Z = algebraMap k _ a' := by
    rw [hZ, OMA.Aux301548.L1 _ _ u (OMA.Aux301548.gx_rel _ _)]
    congr 1; rw [ha]; linear_combination (u ^ 2 + u) * h2k
  have gzc : Z * OMA.Aux301548.gy a b = OMA.Aux301548.gy a b * Z + OMA.Aux301548.gy a b := by
    rw [hZ]; exact OMA.Aux301548.L2 _ _ _ (OMA.Aux301548.gc_rel _ _)
  have g2 : W * W = algebraMap k _ b' := by
    rw [hW, OMA.Aux301548.L3 _ _ a' _ _ _ g1 (OMA.Aux301548.gy_rel _ _) gzc]
    congr 1
    rw [hb, hα, hβ]
    linear_combination (c * (p ^ 2 + p * q + a' * q ^ 2) + 1) * b' * hc +
      (p * q + q ^ 2) * c ^ 2 * (p ^ 2 + p * q + a' * q ^ 2) * b' * h2k
  have g3 : Z * W = W * Z + W := by
    rw [hW]; exact OMA.Aux301548.L4 _ _ _ _ gzc
  refine ⟨AlgEquiv.ofAlgHom (OMA.Aux301548.liftQ _ _ X Y h1 h2 h3)
    (OMA.Aux301548.liftQ _ _ Z W g1 g2 g3) ?_ ?_⟩
  · apply OMA.Aux301548.extQ
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, OMA.Aux301548.liftQ_x, hZ, map_add,
        AlgHom.commutes, hX]
      rw [add_assoc, huu, add_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, OMA.Aux301548.liftQ_y, hW, map_add,
        map_mul, AlgHom.commutes, OMA.Aux301548.liftQ_x, hZ, hX, OMA.Aux301548.liftQ_y, hY]
      rw [add_assoc, huu, add_zero, ← mul_assoc,
        OMA.Aux301548.L5 _ a' _ _ _ _ (OMA.Aux301548.gx_rel _ _)]
      rw [show α * p + β * q * a' = 1 by rw [hα, hβ]; linear_combination hc,
        show α * q + β * p - β * q = 0 by rw [hα, hβ]; linear_combination c * p * q * h2k]
      simp
  · apply OMA.Aux301548.extQ
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, OMA.Aux301548.liftQ_x, hZ, map_add,
        AlgHom.commutes, hX]
      rw [add_assoc, huu, add_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, OMA.Aux301548.liftQ_y, hY, map_add,
        map_mul, AlgHom.commutes, OMA.Aux301548.liftQ_x]
      rw [hW, ← mul_assoc, OMA.Aux301548.L5 _ a' _ _ _ _ g1]
      rw [show p * α + q * β * a' = 1 by rw [hα, hβ]; linear_combination hc,
        show p * β + q * α - q * β = 0 by rw [hα, hβ]; linear_combination c * p * q * h2k]
      simp
