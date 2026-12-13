import OMAStatements.S_mo_396619
import Mathlib

-- Problem: mo-396619
-- Upstream: https://mathoverflow.net/questions/396619
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_396619
namespace OMA.Aux_mo_396619

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

def block : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K →ₗ[K] Matrix n n K where
  toFun M := M.val.toBlocks₁₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma equiv (g : GL n K) (M : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K) :
    block (slConjAction glToSL g M) = g.val * block M * (g⁻¹).val := by
  change ((glToSL g).val * M.val *
    ((Matrix.SpecialLinearGroup.toGL (glToSL g))⁻¹).val).toBlocks₁₁ =
      g.val * M.val.toBlocks₁₁ * (g⁻¹).val
  rw [← map_inv, ← map_inv]
  change (Matrix.fromBlocks g.val 0 0 (Matrix.diagonal fun _ : Unit ↦ g.val.det⁻¹) *
    M.val * Matrix.fromBlocks (g⁻¹).val 0 0
      (Matrix.diagonal fun _ : Unit ↦ (g⁻¹).val.det⁻¹)).toBlocks₁₁ = _
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M.val, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

lemma trivialH {I H V : Type*} [Group H] [AddCommGroup V] [Module K V]
    (P : PrincipalCocycle I H) (ρ : H →* Module.End K V) (x : CechH1 P ρ) :
    x = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [QuotientAddGroup.eq_zero_iff]
  cases a with
  | mk f hf =>
    cases isEmpty_or_nonempty I with
    | inl h =>
      refine ⟨fun _ => 0, ?_⟩
      rw [cechCoboundary, CechZ1.mk.injEq]
      funext i
      exact isEmptyElim i
    | inr h =>
      obtain ⟨k⟩ := h
      refine ⟨fun i => f i k, ?_⟩
      rw [cechCoboundary, CechZ1.mk.injEq]
      funext i j
      exact sub_eq_iff_eq_add.mpr (hf i j k)

lemma project (W : Submodule K (Matrix n n K))
    (nd : ∀ X ∈ W, (∀ Y ∈ W, (X * Y).trace = 0) → X = 0) :
    ∃ p : Matrix n n K →ₗ[K] W, (∀ X : W, p X.val = X) ∧
      ∀ (g : GL n K) (X : Matrix n n K),
        (∀ Y ∈ W, (g⁻¹).val * Y * g.val ∈ W) →
        g.val * (p X).val * (g⁻¹).val ∈ W →
        (p (g.val * X * (g⁻¹).val)).val = g.val * (p X).val * (g⁻¹).val := by
  let B : Matrix n n K →ₗ[K] Module.Dual K W :=
    { toFun := fun X =>
        { toFun := fun Y => (X * Y.val).trace
          map_add' := by intros; simp [Matrix.mul_add]
          map_smul' := by intros; simp }
      map_add' := by intros; ext; simp [Matrix.add_mul]
      map_smul' := by intros; ext; simp }
  have inj : Function.Injective (B.comp W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X h
    apply Subtype.ext
    apply nd X.val X.property
    intro Y hy
    exact DFunLike.congr_fun h (⟨Y, hy⟩ : W)
  let e := LinearEquiv.ofInjectiveOfFinrankEq (B.comp W.subtype) inj
    Subspace.dual_finrank_eq.symm
  let p := e.symm.toLinearMap.comp B
  have hp (X : Matrix n n K) : B (p X).val = B X := e.apply_symm_apply (B X)
  refine ⟨p, fun X => e.symm_apply_apply X, ?_⟩
  intro g X hg hy
  suffices p (g.val * X * (g⁻¹).val) = ⟨_, hy⟩ from congrArg Subtype.val this
  apply inj
  change B (p _).val = B (g.val * (p X).val * (g⁻¹).val)
  rw [hp]
  apply LinearMap.ext
  intro Y
  have h := DFunLike.congr_fun (hp X) (⟨_, hg Y.val Y.property⟩ : W)
  change ((p X).val * ((g⁻¹).val * Y.val * g.val)).trace =
    (X * ((g⁻¹).val * Y.val * g.val)).trace at h
  change (g.val * X * (g⁻¹).val * Y.val).trace =
    (g.val * (p X).val * (g⁻¹).val * Y.val).trace
  simp only [Matrix.mul_assoc] at h ⊢
  rw [Matrix.trace_mul_comm g.val, Matrix.trace_mul_comm g.val]
  simpa only [Matrix.mul_assoc] using h.symm

end OMA.Aux_mo_396619

open OMA.Aux_mo_396619

theorem OMA.solution : type_of% @OMA.S_mo_396619.main := by
  constructor
  · intro K _ n _ _
    refine ⟨?_, ?_, block, fun _ => rfl, equiv⟩
    · intro g h e
      apply Units.ext
      exact congrArg (fun A : Matrix.SpecialLinearGroup (n ⊕ Unit) K =>
        A.val.toBlocks₁₁) e
    · intro X Y e
      exact congrArg block e
  · intro K _ n _ _ G W hw nd
    obtain ⟨p, hp, he⟩ := project W.toSubmodule nd
    refine ⟨⟨p.comp block, fun X => hp X, ?_⟩, ?_⟩
    · intro g M
      apply Subtype.ext
      change (p (block (slConjAction glToSL g.val M))).val =
        g.val.val * (p (block M)).val * (g.val⁻¹).val
      rw [equiv]
      exact he g.val (block M) (by
        intro Y hy
        have h := hw g⁻¹ Y hy
        change (g.val⁻¹).val * Y * ((g.val⁻¹)⁻¹).val ∈ W.toSubmodule at h
        rwa [inv_inv] at h) (hw g _ (p (block M)).property)
    · intro I P x y _
      exact (trivialH _ _ x).trans (trivialH _ _ y).symm
