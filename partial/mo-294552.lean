import OMAStatements.S_mo_294552
import Mathlib

-- ID: mo-294552
-- UTC: 2026-12-26T16:38:03Z
-- SHA: d0038c9e0f5aaa029bd405e8dd27c745d2fb13d8
-- Model: GPT-6
-- The rank calculation for powers works even with torsion.
-- It remains to construct powers with the expected geometric properties
-- and to establish unbounded ranks in dimension one.
open OMA.S_mo_294552 AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory MonObj GrpObj TensorProduct

set_option maxHeartbeats 800000 in
theorem OMA.partial_1 {A B : CommGrp RationalSchemes} {g : ℕ}
    (p : Fin g → (B.X ⟶ A.X)) [∀ i, IsMonHom (p i)]
    (hp : IsLimit (Fan.mk B.X p)) :
    mordellWeilRank B = (g : Cardinal) * mordellWeilRank A := by
  classical
  let V := Additive ((𝟙_ RationalSchemes) ⟶ A.X)
  let e : Additive ((𝟙_ RationalSchemes) ⟶ B.X) ≃+ (Fin g → V) :=
    { toFun := fun x i => Additive.ofMul (x.toMul ≫ p i)
      invFun := fun y => Additive.ofMul (Fan.IsLimit.lift hp (fun i => (y i).toMul))
      left_inv := by
        intro x
        apply Additive.toMul.injective
        apply Fan.IsLimit.hom_ext hp
        intro i
        exact Fan.IsLimit.fac hp (fun j => x.toMul ≫ p j) i
      right_inv := by
        intro y
        funext i
        exact congrArg Additive.ofMul (Fan.IsLimit.fac hp (fun j => (y j).toMul) i)
      map_add' := by
        intro x y
        funext i
        exact congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul (p i)) }
  unfold mordellWeilRank
  rw [(e.toIntLinearEquiv).rank_eq]
  have bc (W : Type) [AddCommGroup W] :
      Module.rank ℚ (ℚ ⊗[ℤ] W) = Module.rank ℤ W :=
    (TensorProduct.isBaseChange ℤ W ℚ).rank_eq
  rw [← bc (Fin g → V), (TensorProduct.piRight ℤ ℚ ℚ (fun _ : Fin g => V)).rank_eq,
    rank_fun_eq_lift_mul]
  simp [bc, V]

set_option maxHeartbeats 800000 in
theorem OMA.partial_2
    (powers : ∀ (A : CommGrp RationalSchemes), IsAbelianVariety A →
      topologicalKrullDim A.X.left = (1 : WithBot ℕ∞) →
      ∀ g : ℕ, 1 ≤ g → ∃ (B : CommGrp RationalSchemes) (p : Fin g → (B.X ⟶ A.X)),
        IsAbelianVariety B ∧ topologicalKrullDim B.X.left = (g : WithBot ℕ∞) ∧
        (∀ i, IsMonHom (p i)) ∧ Nonempty (IsLimit (Fan.mk B.X p))) :
    (type_of% @OMA.S_mo_294552.main) ↔
      ∀ C : ℝ, 0 < C → ∃ (A : CommGrp RationalSchemes) (r : ℕ),
        IsAbelianVariety A ∧ topologicalKrullDim A.X.left = (1 : WithBot ℕ∞) ∧
        mordellWeilRank A = (r : Cardinal) ∧ (r : ℝ) > C := by
  constructor
  · intro h C hC
    simpa using h 1 le_rfl C hC
  · intro h g hg C hC
    obtain ⟨A, r, ha, hd, hr, hgt⟩ := h C hC
    obtain ⟨B, p, hb, hd', hm, ⟨hp⟩⟩ := powers A ha hd g hg
    let _ := hm
    refine ⟨B, g * r, hb, hd', ?_, ?_⟩
    · rw [OMA.partial_1 p hp, hr, Nat.cast_mul]
    · rw [Nat.cast_mul, mul_comm C]
      exact mul_lt_mul_of_pos_left hgt (by exact_mod_cast (show 0 < g by omega))

