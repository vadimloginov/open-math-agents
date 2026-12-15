import OMAStatements.S_mo_484753
import Mathlib

-- Problem: mo-484753
-- Upstream: https://mathoverflow.net/questions/484753
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_484753

namespace OMA.Aux_mo_484753
open LinearMap Module

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

lemma negdet (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] :
    LinearMap.det (-LinearMap.id : X →ₗ[ℝ] X) = (-1 : ℝ) ^ finrank ℝ X := by
  simpa using LinearMap.det_smul (-1 : ℝ) (LinearMap.id : X →ₗ[ℝ] X)

lemma formdet (B : LinearMap.BilinForm ℝ E) (t : E →ₗ[ℝ] E)
    (hp : ∀ x, B x x = 0 → x = 0) (ht : ∀ x y, B x (t y) = B y x) :
    LinearMap.det t = 1 := by
  classical
  let b := Module.finBasis ℝ E
  have hn : B.Nondegenerate :=
    ⟨fun x h => hp x (h x), fun x h => hp x (h x)⟩
  have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  have he : LinearMap.BilinForm.toMatrix b B * LinearMap.toMatrix b b t =
      (LinearMap.BilinForm.toMatrix b B).transpose := by
    rw [← LinearMap.BilinForm.toMatrix_compRight]
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.transpose_apply]
    exact ht _ _
  apply mul_left_cancel₀ h
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_mul, he, Matrix.det_transpose, mul_one]

lemma orthdet {n : ℕ} (f : E →ₗ[ℝ] (Fin n → ℝ)) (hf : Function.Injective f)
    (t : E →ₗ[ℝ] E) (ho : ∀ x y, f (t x) ⬝ᵥ f (t y) = f x ⬝ᵥ f y) :
    LinearMap.det t = (-1 : ℝ) ^ finrank ℝ (LinearMap.ker (t + LinearMap.id)) := by
  let a := t + LinearMap.id
  let R := LinearMap.range a
  let K := LinearMap.ker a
  have hk (x : E) (hx : x ∈ K) : t x = -x := eq_neg_of_add_eq_zero_left hx
  have hd : Disjoint R K := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨y, rfl⟩ hx
    apply hf
    rw [map_zero, ← dotProduct_self_eq_zero]
    have h := ho y (a y)
    rw [hk _ hx, map_neg, dotProduct_neg] at h
    conv_lhs => lhs; change f (t y + y)
    rw [map_add, add_dotProduct]
    linarith
  have hc : IsCompl R K :=
    (Submodule.isCompl_iff_disjoint R K a.finrank_range_add_finrank_ker.ge).mpr hd
  let s : R →ₗ[ℝ] R := t.restrict (p := R) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨t y, show t (t y) + t y = t (t y + y) by rw [map_add]⟩)
  let g := f.comp R.subtype
  let B : LinearMap.BilinForm ℝ R := LinearMap.mk₂ ℝ
    (fun x y : R => (g (s x) + g x) ⬝ᵥ g y)
    (by intros; rw [map_add, map_add, map_add, add_add_add_comm, add_dotProduct])
    (by intros; rw [map_smul, map_smul, map_smul, ← smul_add, smul_dotProduct])
    (by intros; rw [map_add, dotProduct_add])
    (by intros; rw [map_smul, dotProduct_smul])
  have hs : LinearMap.det s = 1 := by
    apply formdet B
    · intro x hx
      change (g (s x) + g x) ⬝ᵥ g x = 0 at hx
      rw [add_dotProduct] at hx
      have hh : g (s x) ⬝ᵥ g (s x) = g x ⬝ᵥ g x := ho _ _
      apply Subtype.ext
      apply Submodule.disjoint_def.mp hd x.val x.property
      change a x.val = 0
      apply hf
      rw [map_zero, ← dotProduct_self_eq_zero]
      change f (t x.val + x.val) ⬝ᵥ f (t x.val + x.val) = 0
      rw [map_add]
      change (g (s x) + g x) ⬝ᵥ (g (s x) + g x) = 0
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (g x) (g (s x))]
      linarith
    · intro x y
      change (g (s x) + g x) ⬝ᵥ g (s y) = (g (s y) + g y) ⬝ᵥ g x
      have hh : g (s x) ⬝ᵥ g (s y) = g x ⬝ᵥ g y := ho _ _
      rw [add_dotProduct, add_dotProduct, hh, dotProduct_comm (g x) (g y),
        dotProduct_comm (g x) (g (s y)), add_comm]
  let e := R.prodEquivOfIsCompl K hc
  let d := s.prodMap (-LinearMap.id : K →ₗ[ℝ] K)
  have he : t = e.toLinearMap.comp (d.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y,z⟩, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change t (y.val + z.val) = t y.val + -z.val
    rw [map_add, hk _ z.property]
  conv_lhs => rw [he, LinearMap.det_conj]
  unfold d
  rw [LinearMap.det_prodMap, hs, one_mul, negdet]

variable {G : Type} [Group G] {n m : ℕ}

lemma fixedDet (V : OrthogonalRep G n) (T : EquivOrthAut V) (H : Subgroup G) :
    LinearMap.det (fixedRestriction V T H) =
      (-1 : ℝ) ^ finrank ℝ (negOneFixedSubspace V T H) := by
  let F := fixedSubspace V H
  let K := LinearMap.ker (fixedRestriction V T H + LinearMap.id)
  let e : K ≃ₗ[ℝ] negOneFixedSubspace V T H :=
    { toFun := fun x => ⟨x.val.val, congrArg F.subtype (show
        fixedRestriction V T H x.val + x.val = 0 from x.property), x.val.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.2⟩, Subtype.ext x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq]
  exact orthdet F.subtype F.subtype_injective _ (fun x y => T.isOrth _ _)

lemma sumSign (V : OrthogonalRep G n) (W : OrthogonalRep G m) (H : Subgroup G) :
    tomDieckSign (directSumRep V W) H = tomDieckSign V H * tomDieckSign W H := by
  let U := directSumRep V W
  let L := fun x : Fin (n+m) → ℝ => fun j : Fin n => x (Fin.castAdd m j)
  let R := fun x : Fin (n+m) → ℝ => fun j : Fin m => x (Fin.natAdd n j)
  have hl (g : G) (x) : L (U.ρ g x) = V.ρ g (L x) := by
    funext j
    simp [L, U, directSumRep, j.isLt]
  have hr (g : G) (x) : R (U.ρ g x) = W.ρ g (R x) := by
    funext j
    simp [R, U, directSumRep, Fin.natAdd]
  have he (x y) (h : L x = L y) (k : R x = R y) : x = y := by
    calc
      x = Fin.append (L x) (R x) := Fin.append_castAdd_natAdd.symm
      _ = y := by rw [h,k]; exact Fin.append_castAdd_natAdd
  let e : fixedSubspace U H ≃ₗ[ℝ] (fixedSubspace V H × fixedSubspace W H) :=
    { toFun := fun x =>
        (⟨L x.val, fun g hg => by rw [← hl, x.property g hg]⟩,
         ⟨R x.val, fun g hg => by rw [← hr, x.property g hg]⟩)
      invFun := fun p => ⟨Fin.append p.1.val p.2.val, by
        intro g hg
        apply he
        · rw [hl]
          simp only [L, Fin.append_left]
          exact p.1.property g hg
        · rw [hr]
          simp only [R, Fin.append_right]
          exact p.2.property g hg⟩
      left_inv := fun x => Subtype.ext Fin.append_castAdd_natAdd
      right_inv := fun p => Prod.ext (Subtype.ext (funext (Fin.append_left _ _)))
        (Subtype.ext (funext (Fin.append_right _ _)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold tomDieckSign
  rw [e.finrank_eq, Module.finrank_prod, pow_add]

lemma squareSign (V : OrthogonalRep G n) (H : Subgroup G) :
    tomDieckSign (directSumRep V V) H = 1 := by
  rw [sumSign, tomDieckSign, ← sq, ← pow_mul, mul_comm, pow_mul]
  norm_num

lemma complexSign (V : OrthogonalRep G n) (h : HasEquivComplexStructure V) (H : Subgroup G) :
    tomDieckSign V H = 1 := by
  obtain ⟨J, hJ, hc⟩ := h
  let F := fixedSubspace V H
  let j : F →ₗ[ℝ] F := J.restrict (p := F) (by
    intro x hx g hg
    rw [← hc, hx g hg])
  have hj : j.comp j = -LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun hJ x.val)
  have he := congrArg LinearMap.det hj
  rw [LinearMap.det_comp, negdet] at he
  have hn : 0 ≤ (-1 : ℝ) ^ finrank ℝ F := by rw [← he]; exact mul_self_nonneg _
  have hs : ((-1 : ℝ) ^ finrank ℝ F) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have ht : (-1 : ℝ) ^ finrank ℝ F = 1 := by nlinarith
  unfold tomDieckSign
  exact_mod_cast ht

noncomputable def triv : OrthogonalRep C2 1 where
  ρ := 1
  isOrth _ _ _ := rfl

noncomputable def sgn : OrthogonalRep C2 1 where
  ρ :=
    { toFun := fun g => match g with
        | .one => 1
        | .neg => -1
      map_one' := rfl
      map_mul' := by
        intro a b
        cases a <;> cases b
        · exact (one_mul _).symm
        · exact (one_mul _).symm
        · exact (mul_one _).symm
        · change (1 : Module.End ℝ (Fin 1 → ℝ)) = -1 * -1
          apply LinearMap.ext
          intro x
          change x = - -x
          exact (neg_neg x).symm }
  isOrth g x y := by
    cases g
    · rfl
    · change (-x) ⬝ᵥ (-y) = _
      rw [neg_dotProduct, dotProduct_neg, neg_neg]

lemma trivSign (H : Subgroup C2) : tomDieckSign triv H = -1 := by
  have he : fixedSubspace triv H = ⊤ := top_unique fun _ _ _ _ => rfl
  rw [tomDieckSign, he]
  simp

lemma sgnBot : tomDieckSign sgn ⊥ = -1 := by
  have he : fixedSubspace sgn ⊥ = ⊤ := by
    apply top_unique
    intro x _ g hg
    rw [Subgroup.mem_bot.mp hg, map_one, Module.End.one_apply]
  rw [tomDieckSign, he]
  simp

lemma sgnTop : tomDieckSign sgn ⊤ = 1 := by
  have he : fixedSubspace sgn ⊤ = ⊥ := by
    apply bot_unique
    intro x hx
    have h : -x = x := hx C2.neg trivial
    change x = 0
    funext i
    have hi : -(x i) = x i := congrFun h i
    change x i = 0
    linarith
  rw [tomDieckSign, he]
  simp

lemma realize (u : Subgroup C2 → ℤ) (hu : ∀ H, u H = 1 ∨ u H = -1) :
    ∃ (n : ℕ) (V : OrthogonalRep C2 n), ∀ H, tomDieckSign V H = u H := by
  suffices ∃ (n : ℕ) (V : OrthogonalRep C2 n),
      tomDieckSign V ⊥ = u ⊥ ∧ tomDieckSign V ⊤ = u ⊤ by
    obtain ⟨n,V,hb,ht⟩ := this
    refine ⟨n,V,fun H => ?_⟩
    by_cases h : C2.neg ∈ H
    · have he : H = ⊤ := by
        apply top_unique
        intro g _
        cases g
        · exact H.one_mem
        · exact h
      rwa [he]
    · have he : H = ⊥ := by
        apply bot_unique
        intro g hg
        cases g
        · exact Subgroup.mem_bot.mpr rfl
        · exact (h hg).elim
      rwa [he]
  rcases hu ⊥ with hb | hb <;> rcases hu ⊤ with ht | ht
  · exact ⟨_, directSumRep triv triv, by rw [squareSign,hb], by rw [squareSign,ht]⟩
  · exact ⟨_, directSumRep triv sgn, by rw [sumSign,trivSign,sgnBot,hb]; norm_num,
      by rw [sumSign,trivSign,sgnTop,ht,mul_one]⟩
  · exact ⟨_, sgn, sgnBot.trans hb.symm, sgnTop.trans ht.symm⟩
  · exact ⟨_, triv, (trivSign _).trans hb.symm, (trivSign _).trans ht.symm⟩

end OMA.Aux_mo_484753

open OMA.Aux_mo_484753

theorem OMA.solution : type_of% @OMA.S_mo_484753.main := by
  refine ⟨?_, ?_, fun _ _ _ _ => sumSign, fun _ _ _ => squareSign,
    fun _ _ _ => complexSign, realize⟩
  · intro G inst n V T
    refine ⟨?_, fixedDet V T⟩
    intro g x hx
    change T.toLinearMap x + x = 0 at hx
    change T.toLinearMap (V.ρ g x) + V.ρ g x = 0
    rw [T.comm, ← map_add, hx, map_zero]
  · intro G inst n V H
    have he : fixedRestriction V (negIdAut V) H = -LinearMap.id := rfl
    rw [he, negdet, tomDieckSign]
    push_cast
    rfl
