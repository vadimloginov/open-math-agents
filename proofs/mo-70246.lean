import OMAStatements.S_mo_70246
import Mathlib

-- Problem: mo-70246
-- Upstream: https://mathoverflow.net/questions/70246
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_70246
open OMA.S_mo_70246
open scoped TensorProduct Pointwise

variable (A G : Type*) [CommRing A] [Group G] [Finite G] [MulSemiringAction G A]
variable (C : Type*) [CommRing C] [Algebra (InvariantRing A G) C]

noncomputable abbrev act : MulSemiringAction G (AtlasRing A G C) where
  smul g := atlasAction A G C g
  smul_zero g := map_zero _
  smul_add g := map_add _
  smul_one g := map_one _
  smul_mul g := map_mul _
  one_smul x := by
    change atlasAction A G C 1 x = x
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul c a => simp [atlasAction]
  mul_smul g h x := by
    change atlasAction A G C (g*h) x = atlasAction A G C g (atlasAction A G C h x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul c a => simp [atlasAction, mul_smul]

theorem fixed [Module.Flat (InvariantRing A G) C] (x : AtlasRing A G C)
    (hx : ∀ g, atlasAction A G C g x = x) :
    ∃ c, atlasProjection A G C c = x := by
  classical
  let := Fintype.ofFinite G
  let R := InvariantRing A G
  let i := Algebra.linearMap R A
  let d : A →ₗ[R] (G → A) := LinearMap.pi fun g =>
    (MulSemiringAction.toAlgHom R A g).toLinearMap - LinearMap.id
  have hd (a : A) (g : G) : d a g = g • a - a := rfl
  have he : Function.Exact i d := by
    intro a
    constructor
    · intro h
      exact ⟨⟨a, fun g => sub_eq_zero.mp (show g • a - a = 0 from congrFun h g)⟩, rfl⟩
    · rintro ⟨r, rfl⟩
      funext g
      rw [hd, show g • i r = i r from r.property g, sub_self]
      rfl
  let e := TensorProduct.piRight R R C (fun _ : G => A)
  have heq (z : C ⊗[R] A) (g : G) :
      e (d.lTensor C z) g = atlasAction A G C g z - z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, map_add, Pi.add_apply, hu, hv, map_add]
      abel
    | tmul c a =>
      simp [e, TensorProduct.piRight_apply, hd, TensorProduct.tmul_sub, atlasAction]
      rfl
  have hz : d.lTensor C x = 0 := by
    apply e.injective
    funext g
    rw [heq, hx, sub_self, map_zero]
    rfl
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact C he x).mp hz
  clear hx hz
  refine ⟨TensorProduct.rid R C z, ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul c r =>
    rw [TensorProduct.rid_tmul, LinearMap.lTensor_tmul]
    change (r • c) ⊗ₜ[R] (1 : A) = c ⊗ₜ[R] (algebraMap R A r)
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

theorem descent [Module.Flat (InvariantRing A G) C] (V : Type*) :
    Function.Bijective (unitOnSections A G C V) := by
  let B := AtlasRing A G C
  let _ : MulSemiringAction G B := act A G C
  have _ : Algebra.IsInvariant C B G := ⟨fixed A G C⟩
  have _ : SMulCommClass G C B := by
    constructor
    intro g c x
    rw [Algebra.smul_def, Algebra.smul_def, MulSemiringAction.smul_mul]
    congr 1
    change atlasAction A G C g (c ⊗ₜ[InvariantRing A G] (1 : A)) = _
    simp [atlasAction]
    rfl
  let p := atlasProjection A G C
  let f := PrimeSpectrum.comap p
  have hi : p.IsIntegral := (Algebra.IsInvariant.isIntegral C B G).1
  have hj : Function.Injective p :=
    Algebra.TensorProduct.includeLeft_injective (S := InvariantRing A G) (A := C)
      (B := A) (R := InvariantRing A G) Subtype.val_injective
  have hs : Function.Surjective f := hi.comap_surjective hj
  have hq := (PrimeSpectrum.isClosedMap_comap_of_isIntegral p hi).isQuotientMap
    (PrimeSpectrum.continuous_comap p) hs
  constructor
  · intro s t h
    ext y
    obtain ⟨x, rfl⟩ := hs y
    exact congrArg (fun u : QuotientStackSections A G C V => u.val x) h
  · intro s
    have hc (x y : PrimeSpectrum B) (h : f x = f y) : s.val x = s.val y := by
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B G
        x.asIdeal y.asIdeal (congrArg PrimeSpectrum.asIdeal h)
      have hy : y = PrimeSpectrum.comap (atlasAction A G C g⁻¹) x := by
        apply PrimeSpectrum.ext
        rw [hg, Ideal.pointwise_smul_eq_comap]
        rfl
      rw [hy]
      exact (s.property _ _).symm
    choose j hj' using hs
    let t := fun y => s.val (j y)
    have ht : t ∘ f = s.val := funext fun x => hc _ _ (hj' _)
    have hl : IsLocallyConstant t := by
      intro U
      rw [← hq.isCoinducing.isOpen_preimage]
      change IsOpen ((t ∘ f) ⁻¹' U)
      rw [ht]
      exact s.val.isLocallyConstant U
    refine ⟨⟨t, hl⟩, Subtype.ext ?_⟩
    exact LocallyConstant.ext (congrFun ht)

end OMA.Aux_mo_70246

theorem OMA.solution : type_of% @OMA.S_mo_70246.main := by
  intro K A G _ _ _ _ _ _ _ _ _ ℓ _ _ C _ _ _
  exact OMA.Aux_mo_70246.descent A G C (Padic ℓ)
