import OMAStatements.S_mo_163492
import Mathlib

-- Problem: mo-163492
-- Upstream: https://mathoverflow.net/questions/163492
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_163492

namespace OMA.Aux_mo_163492
universe u

lemma byFibers {A B : Type*} [Finite B] (f : A → B)
    (h : ∀ b, Finite {a // f a = b}) : Finite A := by
  exact Finite.of_surjective (fun z : Σ b, {a // f a = b} => z.2.1)
    (fun a => ⟨⟨f a, a, rfl⟩, rfl⟩)

lemma ringQ {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (h : f.Etale) : f.QuasiFinite := by
  let := f.toAlgebra
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp h
  exact RingHom.quasiFinite_algebraMap.mpr inferInstance

lemma etaleQ {A B : Scheme.{u}} (f : A ⟶ B) [Etale f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  exact ringQ _ (f.etale_appLE hU hV e)

lemma noeth (X : EtaleGroupoid.{u}) : IsNoetherian X.U := by
  obtain ⟨h, k⟩ := X.finiteType
  have := QuasiCompact.compactSpace_of_compactSpace X.base
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian X.base }

lemma arrows (X : EtaleGroupoid.{u}) : IsNoetherian X.R := by
  have := noeth X
  have := X.finiteType.2
  have := X.separated
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.lift X.src X.tgt X.over_base)
  have := X.src_etale
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian X.src }

variable {K : Type u} [Field K] [IsAlgClosed K]
noncomputable abbrev T (K : Type u) [Field K] := Spec (CommRingCat.of K)

lemma fin {A B : Scheme.{u}} (f : A ⟶ B) [Etale f] [QuasiCompact f]
    (y : T K ⟶ B) : Finite {x : T K ⟶ A // x ≫ f = y} := by
  let p := pullback.snd f y
  have : Etale p := by unfold p; infer_instance
  have : QuasiCompact p := by unfold p; infer_instance
  have := etaleQ p
  have hf : Finite ↥(pullback f y : Scheme) := by
    have hs := p.finite_preimage_singleton (default : T K)
    have he : p ⁻¹' {default} = Set.univ := Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [he] at hs
    exact Set.finite_univ_iff.mp hs
  have := Finite.of_injective _ (pointEquivClosedPoint p).injective
  refine Finite.of_injective (fun x : {x : T K ⟶ A // x ≫ f = y} =>
    (⟨pullback.lift x.val (𝟙 _) (by rw [x.property, Category.id_comp]),
      pullback.lift_snd ..⟩ : {z : T K ⟶ pullback f y // z ≫ p = 𝟙 _})) ?_
  intro a b e
  exact Subtype.ext (by simpa only [pullback.lift_fst] using congrArg (fun z => z ≫ pullback.fst f y) (congrArg Subtype.val e))

lemma liftAtlas {U : Scheme.{u}} {F : SchemePresheaf.{u}} (a : SchemeYoneda.obj U ⟶ F)
    (h : AlgebraicSpaceAtlas a) (s : F.obj (op (T K))) :
    ∃ t : T K ⟶ U, a.app (op (T K)) t = s := by
  let S := Presheaf.imageSieve a (U := T K) s
  have hm : S ∈ Scheme.etaleTopology (T K) := h.2.imageSieve_mem s
  obtain ⟨V, i, hi, j, hj⟩ := (Scheme.geometricFiber K).jointly_surjective S hm (𝟙 (T K))
  change T K ⟶ V at j
  change j ≫ i = 𝟙 _ at hj
  have hid := S.downward_closed hi j
  rw [hj] at hid
  obtain ⟨t, ht⟩ := hid
  exact ⟨t, by simpa using ht⟩

lemma coarseFin {M N : AlgebraicSpace.{u}} (g : M.presheaf ⟶ N.presheaf)
    (hg : SpaceQuasiFinite g) (y : N.presheaf.obj (op (T K))) :
    Finite {x : M.presheaf.obj (op (T K)) // g.app (op (T K)) x = y} := by
  let b : SchemeYoneda.obj (T K) ⟶ N.presheaf := yonedaEquiv.symm y
  obtain ⟨U, a, ha, p, hp, _, _, hf⟩ := hg (T K) b
  have := hf K (𝟙 (T K))
  let v := a ≫ pullback.fst g b
  let w := fun t : {t : T K ⟶ U // t ≫ p = 𝟙 _} => v.app (op (T K)) t.val
  refine Set.finite_coe_iff.mpr ((Set.finite_range w).subset ?_)
  intro x hx
  change g.app (op (T K)) x = y at hx
  let c : SchemeYoneda.obj (T K) ⟶ M.presheaf := yonedaEquiv.symm x
  have e : c ≫ g = 𝟙 _ ≫ b := by
    rw [Category.id_comp]
    apply yonedaEquiv.injective
    change g.app (op (T K)) (yonedaEquiv c) = yonedaEquiv b
    simpa only [c, b, Equiv.apply_symm_apply] using hx
  let d := pullback.lift c (𝟙 _) e
  obtain ⟨t, ht⟩ := liftAtlas (K := K) a ha (yonedaEquiv d)
  have he : SchemeYoneda.map t ≫ a = d := by
    apply yonedaEquiv.injective
    change a.app (op (T K)) (𝟙 _ ≫ t) = _
    rwa [Category.id_comp]
  have ht' : t ≫ p = 𝟙 _ := by
    apply SchemeYoneda.map_injective
    rw [Functor.map_comp, hp, ← Category.assoc, he, SchemeYoneda.map_id]
    exact pullback.lift_snd ..
  refine ⟨⟨t, ht'⟩, ?_⟩
  have hv : SchemeYoneda.map t ≫ v = c := by
    unfold v
    rw [← Category.assoc, he]
    exact pullback.lift_fst ..
  have hh := congrArg yonedaEquiv hv
  change v.app (op (T K)) (𝟙 _ ≫ t) = yonedaEquiv (yonedaEquiv.symm x) at hh
  rw [Category.id_comp, Equiv.apply_symm_apply] at hh
  exact hh

lemma chartFin (X : EtaleGroupoid.{u}) (M : AlgebraicSpace.{u})
    (q : SchemeYoneda.obj X.U ⟶ M.presheaf) (h : IsCoarse X M q)
    (m : M.presheaf.obj (op (T K))) :
    Finite {x : T K ⟶ X.U // q.app (op (T K)) x = m} := by
  obtain ⟨x, hx⟩ := (h.2.2 K).1 m
  have := arrows X
  have := X.src_etale
  have := fin X.src x
  let w := fun r : {r : T K ⟶ X.R // r ≫ X.src = x} => r.val ≫ X.tgt
  refine Set.finite_coe_iff.mpr ((Set.finite_range w).subset ?_)
  intro z hz
  obtain ⟨r, hr, hr'⟩ := ((h.2.2 K).2 x z).mp (hx.trans (Eq.symm hz))
  exact ⟨⟨r, hr⟩, hr'⟩

lemma composeFin {A B C : Type*} (f : A → B) (g : B → C) (y : C)
    (hf : ∀ b, Finite {a // f a = b}) (hg : Finite {b // g b = y}) :
    Finite {a // g (f a) = y} := by
  refine byFibers (B := {b // g b = y}) (fun a => ⟨f a.val, a.property⟩) ?_
  intro b
  refine Finite.of_injective (fun a => (⟨a.val.val, congrArg Subtype.val a.property⟩ :
    {a // f a = b.val})) ?_
  exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun t : {a // f a = b.val} => t.val) e))

lemma stackFin (X Y : EtaleGroupoid.{u}) (f : PresentationMap X Y)
    (M N : AlgebraicSpace.{u}) (qX : SchemeYoneda.obj X.U ⟶ M.presheaf)
    (qY : SchemeYoneda.obj Y.U ⟶ N.presheaf) (g : M.presheaf ⟶ N.presheaf)
    (hX : IsCoarse X M qX) (hY : IsCoarse Y N qY)
    (induced : qX ≫ g = SchemeYoneda.map f.obj ≫ qY) (hg : SpaceQuasiFinite g)
    (y : T K ⟶ Y.U) :
    Finite {z : T K ⟶ pullback f.obj Y.src // z ≫ pullback.snd f.obj Y.src ≫ Y.tgt = y} := by
  let s := op (T K)
  let A := {x : T K ⟶ X.U // g.app s (qX.app s x) = qY.app s y}
  have : Finite A := composeFin (qX.app s) (g.app s) (qY.app s y)
    (chartFin X M qX hX) (coarseFin g hg _)
  have := arrows Y
  have := Y.tgt_etale
  have := fin Y.tgt y
  let B := {r : T K ⟶ Y.R // r ≫ Y.tgt = y}
  let l := pullback.fst f.obj Y.src
  let r := pullback.snd f.obj Y.src
  have eq (z : T K ⟶ pullback f.obj Y.src) (hz : z ≫ r ≫ Y.tgt = y) :
      g.app s (qX.app s (z ≫ l)) = qY.app s y := by
    have he := congrArg (fun k : SchemeYoneda.obj X.U ⟶ N.presheaf => k.app (op (T K)) (z ≫ l)) induced
    change g.app s (qX.app s (z ≫ l)) = qY.app s ((z ≫ l) ≫ f.obj) at he
    refine he.trans ?_
    apply ((hY.2.2 K).2 ((z ≫ l) ≫ f.obj) y).mpr
    exact ⟨z ≫ r, by simp only [l, r, Category.assoc, pullback.condition], by rwa [Category.assoc]⟩
  refine Finite.of_injective (fun z => ((⟨z.val ≫ l, eq z.val z.property⟩,
    ⟨z.val ≫ r, by rw [Category.assoc]; exact z.property⟩) : A × B)) ?_
  intro a b e
  exact Subtype.ext (pullback.hom_ext (congrArg (fun t : A × B => t.1.val) e)
    (congrArg (fun t : A × B => t.2.val) e))

end OMA.Aux_mo_163492

open OMA.Aux_mo_163492

theorem OMA.solution : type_of% @OMA.S_mo_163492.main := by
  intro X Y f M N qX qY g hX hY induced hg
  have := noeth X
  have := arrows Y
  have := Y.src_etale
  have := Y.tgt_etale
  have : LocallyOfFiniteType (f.obj ≫ Y.base) := by
    rw [f.over_base]
    exact X.finiteType.1
  have := locallyOfFiniteType_of_comp f.obj Y.base
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro K _ _ y
  exact stackFin X Y f M N qX qY g hX hY induced hg y
