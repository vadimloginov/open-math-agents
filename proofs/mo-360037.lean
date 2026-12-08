import OMAStatements.S_mo_360037
import Mathlib

-- Problem: mo-360037
-- Upstream: https://mathoverflow.net/questions/360037
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
universe u v
namespace OMA.Aux360037
section
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

example (G H : C) [GrpObj G] [GrpObj H] : IsMonHom (fst G H) := inferInstance
example (G : C) [GrpObj G]  : IsMonHom η[G] := inferInstance

open scoped MonObj in
lemma lift_mul_lift (T G H : C) [MonObj G] [MonObj H] (a a' : T ⟶ G) (b b' : T ⟶ H) :
    lift a b * lift a' b' = lift (a * a') (b * b') := by
  ext
  · rw [MonObj.mul_comp]; simp
  · rw [MonObj.mul_comp]; simp

open scoped MonObj in
lemma comm_of (G : C) [MonObj G] (φ : G ⊗ G ⟶ G) [IsMonHom φ] (h1 : lift (𝟙 G) (1 : G ⟶ G) ≫ φ = 𝟙 G)
    (h2 : lift (1 : G ⟶ G) (𝟙 G) ≫ φ = 𝟙 G) {T : C} (a b : T ⟶ G) : a * b = b * a := by
  have e1 : lift a (1 : T ⟶ G) ≫ φ = a := by
    have : lift a (1 : T ⟶ G) = a ≫ lift (𝟙 G) (1 : G ⟶ G) := by simp [MonObj.comp_one]
    rw [this, Category.assoc, h1, Category.comp_id]
  have e2 : lift (1 : T ⟶ G) b ≫ φ = b := by
    have : lift (1 : T ⟶ G) b = b ≫ lift (1 : G ⟶ G) (𝟙 G) := by simp [MonObj.comp_one]
    rw [this, Category.assoc, h2, Category.comp_id]
  have k1 : lift a b ≫ φ = a * b := by
    have : lift a b = lift a (1 : T ⟶ G) * lift (1 : T ⟶ G) b := by simp [lift_mul_lift]
    rw [this, MonObj.mul_comp, e1, e2]
  have k2 : lift a b ≫ φ = b * a := by
    have : lift a b = lift (1 : T ⟶ G) b * lift a (1 : T ⟶ G) := by simp [lift_mul_lift]
    rw [this, MonObj.mul_comp, e1, e2]
  rw [← k1, k2]

end

lemma add_idem_right {M : Type*} [AddGroup M] (x k : M) (h : x + x = x) : k + x = k := by
  have : x = 0 := by simpa using h
  simp [this]

lemma add_idem_left {M : Type*} [AddGroup M] (x k : M) (h : x + x = x) : x + k = k := by
  have : x = 0 := by simpa using h
  simp [this]

open OMA.S_mo_360037 in
open scoped MonObj in
lemma comm_of_abelian (S : Scheme.{u}) (h : Abelian (FiniteFlatGroupSchemes S))
    (G : Grp (Over S)) (hG : finiteFlat S G) {T : Over S} (a b : T ⟶ G.X) : a * b = b * a := by
  have := h
  have hQ : finiteFlat S (G ⊗ G) := by
    obtain ⟨h1, h2⟩ := hG
    refine ⟨?_, ?_⟩
    · change IsFinite (G.X ⊗ G.X).hom
      rw [Over.tensorObj_hom]; infer_instance
    · change Flat (G.X ⊗ G.X).hom
      rw [Over.tensorObj_hom]; infer_instance
  have hU : finiteFlat S (𝟙_ (Grp (Over S))) := by
    refine ⟨?_, ?_⟩
    · change IsFinite (𝟙_ (Over S)).hom
      rw [Over.tensorUnit_hom]; exact MorphismProperty.id_mem _ _
    · change Flat (𝟙 S)
      infer_instance
  let GA : FiniteFlatGroupSchemes S := ⟨G, hG⟩
  let Q : FiniteFlatGroupSchemes S := ⟨G ⊗ G, hQ⟩
  let U : FiniteFlatGroupSchemes S := ⟨𝟙_ _, hU⟩
  let z : 𝟙_ (Grp (Over S)) ⟶ G := Grp.homMk (A := 𝟙_ (Grp (Over S))) (B := G) η[G.X]
  let t : GA ⟶ U := ObjectProperty.homMk (toUnit G)
  have ht : t = t + t := by
    apply ObjectProperty.hom_ext
    exact toUnit_unique _ _
  let zA : U ⟶ GA := ObjectProperty.homMk z
  have hz : t ≫ zA + t ≫ zA = t ≫ zA := by rw [← Preadditive.add_comp, ← ht]
  let p1 : Q ⟶ GA := ObjectProperty.homMk (fst G G)
  let p2 : Q ⟶ GA := ObjectProperty.homMk (snd G G)
  let i1 : GA ⟶ Q := ObjectProperty.homMk (lift (𝟙 G) (toUnit G ≫ z))
  let i2 : GA ⟶ Q := ObjectProperty.homMk (lift (toUnit G ≫ z) (𝟙 G))
  have e11 : i1 ≫ p1 = 𝟙 GA := by
    apply ObjectProperty.hom_ext
    exact lift_fst _ _
  have e12 : i1 ≫ p2 = t ≫ zA := by
    apply ObjectProperty.hom_ext
    exact lift_snd _ _
  have e22 : i2 ≫ p2 = 𝟙 GA := by
    apply ObjectProperty.hom_ext
    exact lift_snd _ _
  have e21 : i2 ≫ p1 = t ≫ zA := by
    apply ObjectProperty.hom_ext
    exact lift_fst _ _
  let f : Q ⟶ GA := p1 + p2
  have h1 : i1 ≫ f = 𝟙 GA := by
    rw [Preadditive.comp_add, e11, e12]; exact add_idem_right _ _ hz
  have h2 : i2 ≫ f = 𝟙 GA := by
    rw [Preadditive.comp_add, e22, e21]; exact add_idem_left _ _ hz
  refine comm_of G.X f.hom.hom.hom ?_ ?_ a b
  · have := congrArg (fun k : GA ⟶ GA => k.hom.hom.hom) h1
    exact this
  · have := congrArg (fun k : GA ⟶ GA => k.hom.hom.hom) h2
    exact this
section Hopf
open TensorProduct

variable (R : Type u) [CommRing R] (G : Type u) [Group G] [Fintype G] [DecidableEq G]

/-- The algebra of functions on `G`. -/
def FA : Type u := G → R

noncomputable instance : CommRing (FA R G) := inferInstanceAs (CommRing (G → R))
noncomputable instance : Algebra R (FA R G) := inferInstanceAs (Algebra R (G → R))
instance : Module.Finite R (FA R G) := inferInstanceAs (Module.Finite R (G → R))
instance : Module.Free R (FA R G) := inferInstanceAs (Module.Free R (G → R))

variable {R G}

def e (g : G) : FA R G := (Pi.single g (1 : R) : G → R)

noncomputable def bas : Module.Basis G R (FA R G) := Pi.basisFun R G

omit [Group G] in
lemma bas_apply (g : G) : (bas g : FA R G) = e g := Pi.basisFun_apply R G g

def ev (h : G) : FA R G →ₐ[R] R := Pi.evalAlgHom R (fun _ : G => R) h

omit [Group G] [Fintype G] in
lemma ev_e (h g : G) : ev h (e g : FA R G) = if h = g then 1 else 0 := by
  change (Pi.single g (1 : R) : G → R) h = _
  rw [Pi.single_apply]

omit [Group G] [Fintype G] [DecidableEq G] in
lemma FA_ext {f f' : FA R G} (h : ∀ g, ev g f = ev g f') : f = f' := funext h

omit [Group G] [Fintype G] in
lemma e_mul_e (g h : G) : (e g * e h : FA R G) = if g = h then e g else 0 := by
  apply FA_ext
  intro k
  rw [map_mul, ev_e, ev_e]
  split_ifs with h1 h2 h3 <;> simp_all [ev_e]

omit [Group G] in
lemma sum_e : (∑ g : G, e g : FA R G) = 1 := by
  apply FA_ext
  intro k
  simp [ev_e]

omit [Group G] in
lemma lin_ext {M : Type*} [AddCommGroup M] [Module R M] {f f' : FA R G →ₗ[R] M}
    (h : ∀ g, f (e g) = f' (e g)) : f = f' :=
  bas.ext (fun g => by rw [bas_apply]; exact h g)

noncomputable def comulL : FA R G →ₗ[R] FA R G ⊗[R] FA R G :=
  bas.constr R (fun g => ∑ a : G, e a ⊗ₜ[R] e (a⁻¹ * g))

lemma comulL_e (g : G) :
    comulL (e g : FA R G) = ∑ a : G, e a ⊗ₜ[R] e (a⁻¹ * g) := by
  rw [← bas_apply, comulL, Module.Basis.constr_basis]

noncomputable def antiL : FA R G →ₗ[R] FA R G :=
  bas.constr R (fun g => e g⁻¹)

lemma antiL_e (g : G) : antiL (e g : FA R G) = e g⁻¹ := by
  rw [← bas_apply, antiL, Module.Basis.constr_basis]

noncomputable instance : CoalgebraStruct R (FA R G) where
  comul := comulL
  counit := (ev 1).toLinearMap

lemma comul_e (g : G) :
    Coalgebra.comul (R := R) (e g : FA R G) = ∑ a : G, e a ⊗ₜ[R] e (a⁻¹ * g) := comulL_e g

lemma counit_apply (f : FA R G) : Coalgebra.counit (R := R) f = ev 1 f := rfl

noncomputable instance : Coalgebra R (FA R G) where
  coassoc := by
    apply lin_ext
    intro g
    simp only [LinearMap.comp_apply, comul_e, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, sum_tmul, tmul_sum, TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ fun a => ?_
    simp
  rTensor_counit_comp_comul := by
    apply lin_ext
    intro g
    simp [comul_e, counit_apply, ev_e, ite_tmul]
  lTensor_counit_comp_comul := by
    apply lin_ext
    intro g
    simp only [LinearMap.comp_apply, comul_e, map_sum, LinearMap.lTensor_tmul, counit_apply,
      ev_e, tmul_ite, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      apply hb
      rw [eq_comm, inv_mul_eq_one] at h
      exact h
    · simp

noncomputable instance : Bialgebra R (FA R G) where
  counit_one := map_one (ev 1)
  mul_compr₂_counit := by
    ext f f'
    exact map_mul (ev 1) f f'
  comul_one := by
    rw [← sum_e, map_sum]
    simp only [comul_e]
    rw [Finset.sum_comm, Algebra.TensorProduct.one_def]
    conv_rhs => rw [← sum_e, sum_tmul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← tmul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun g => rfl
  mul_compr₂_comul := by
    apply lin_ext
    intro g
    apply lin_ext
    intro h
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply, comul_e,
      e_mul_e, Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    by_cases hgh : g = h
    · subst hgh
      simp [comul_e, ite_tmul]
    · simp [hgh, ite_tmul]

noncomputable instance : HopfAlgebra R (FA R G) where
  antipode := antiL
  mul_antipode_rTensor_comul := by
    apply lin_ext
    intro g
    simp only [LinearMap.comp_apply, comul_e, map_sum, LinearMap.rTensor_tmul, antiL_e,
      LinearMap.mul'_apply, e_mul_e, counit_apply, ev_e, Algebra.linearMap_apply]
    by_cases hg : g = 1
    · subst hg
      rw [if_pos rfl, map_one, ← sum_e]
      exact Fintype.sum_equiv (Equiv.inv G) _ _ fun a => by simp
    · have : (1 : G) ≠ g := fun h => hg h.symm
      simp [hg, this]
  mul_antipode_lTensor_comul := by
    apply lin_ext
    intro g
    simp only [LinearMap.comp_apply, comul_e, map_sum, LinearMap.lTensor_tmul, antiL_e,
      LinearMap.mul'_apply, e_mul_e, counit_apply, ev_e, Algebra.linearMap_apply]
    by_cases hg : g = 1
    · subst hg
      rw [if_pos rfl, map_one, ← sum_e]
      exact Finset.sum_congr rfl fun a _ => by simp
    · have : (1 : G) ≠ g := fun h => hg h.symm
      simp [hg, this]

end Hopf

section Final
open scoped MonObj

lemma not_comm (R : Type u) [CommRing R] [Nontrivial R] (G : Type u) [Group G] [Fintype G]
    [DecidableEq G] (s t : G) (hst : s * t ≠ t * s)
    (hc : ∀ a b : (Spec (.of R)).asOver (Spec (.of R)) ⟶
      (Spec (.of (FA R G))).asOver (Spec (.of R)), a * b = b * a) : False := by
  have h := hc (Spec.mapMulEquiv (WithConv.toConv (ev s))) (Spec.mapMulEquiv (WithConv.toConv (ev t)))
  rw [← map_mul, ← map_mul] at h
  have h' := Spec.mapMulEquiv.injective h
  have h2 := congrArg (fun k => k.ofConv (e (s * t))) h'
  simp [AlgHom.convMul_apply, comul_e, ev_e] at h2
  have L : (∑ x, if t = x⁻¹ * (s * t) then if s = x then (1 : R) else 0 else 0) = 1 := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have Rr : (∑ x, if s = x⁻¹ * (s * t) then if t = x then (1 : R) else 0 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : t = x
    · subst hx
      rw [if_neg]
      intro h
      apply hst
      rw [eq_inv_mul_iff_mul_eq] at h
      exact h.symm
    · simp [hx]
  rw [L, Rr] at h2
  exact one_ne_zero h2

open OMA.S_mo_360037 in
theorem key : ¬ ∀ (S : Scheme.{u}) [IsLocallyNoetherian S],
    Nonempty (Abelian (FiniteFlatGroupSchemes S)) := by
  intro hmain
  let R := ULift.{u} ℚ
  let P := ULift.{u} (Equiv.Perm (Fin 3))
  obtain ⟨hab⟩ := hmain (Spec (.of R))
  let Gr : Grp (Over (Spec (.of R))) := ⟨(Spec (.of (FA R P))).asOver (Spec (.of R))⟩
  have hG : finiteFlat _ Gr := by
    refine ⟨?_, ?_⟩
    · change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (FA R P))))
      rw [IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.mpr inferInstance
    · change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (FA R P))))
      rw [Flat.SpecMap_iff]
      exact (RingHom.flat_algebraMap_iff).mpr inferInstance
  refine not_comm R P ⟨Equiv.swap 0 1⟩ ⟨Equiv.swap 1 2⟩ ?_
    (fun a b => comm_of_abelian _ hab Gr hG a b)
  intro h
  have := congrArg ULift.down h
  revert this
  decide

end Final

end OMA.Aux360037

theorem OMA.disproof : ¬ type_of% @OMA.S_mo_360037.main := by
  exact OMA.Aux360037.key
