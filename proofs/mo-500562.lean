import OMAStatements.S_mo_500562
import Mathlib

-- Problem: mo-500562
-- Upstream: https://mathoverflow.net/questions/500562
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_500562.main := by
  intro X k _ _ _ P C _ _ _ _ _ _ A B _ η H _ d base M x _ n hn
  classical
  obtain ⟨e⟩ := SimplyConnectedSpace.equiv_unit (X := X)
  have hs : ∀ (a b : FundamentalGroupoid X) (f g : a ⟶ b), f = g := fun a b f g =>
    e.functor.map_injective (Subsingleton.elim _ _)
  have hp : ∀ a b : FundamentalGroupoid X, Nonempty (a ⟶ b) := fun a b =>
    ⟨e.functor.preimage (eqToHom (Subsingleton.elim _ _))⟩
  let p : ∀ a b : FundamentalGroupoid X, (a ⟶ b) := fun a b => (hp a b).some
  let b := Module.finBasis k (M.obj x)
  let pr : Fin (Module.finrank k (M.obj x)) → (M ⟶ OMA.S_mo_500562.unitSystem X k) := fun i =>
    { app := fun y => M.map (p y x) ≫ ModuleCat.ofHom (b.coord i)
      naturality := by
        intro y z f
        have h : M.map f ≫ M.map (p z x) = M.map (p y x) := by
          rw [← M.map_comp]; exact congrArg _ (hs _ _ _ _)
        rw [← Category.assoc, h]
        exact (Category.comp_id _).symm }
  let inc : Fin (Module.finrank k (M.obj x)) → (OMA.S_mo_500562.unitSystem X k ⟶ M) := fun i =>
    { app := fun y => ModuleCat.ofHom (LinearMap.toSpanSingleton k (M.obj x) (b i)) ≫ M.map (p x y)
      naturality := by
        intro y z f
        have h : M.map (p x y) ≫ M.map f = M.map (p x z) := by
          rw [← M.map_comp]; exact congrArg _ (hs _ _ _ _)
        rw [Category.assoc, h]
        exact Category.id_comp _ }
  have key : 𝟙 M = ∑ i, pr i ≫ inc i := by
    apply NatTrans.ext
    funext y
    rw [NatTrans.app_sum]
    have h0 : 𝟙 (M.obj x) = ∑ i, ModuleCat.ofHom (b.coord i) ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k (M.obj x) (b i)) := by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_sum]
      apply LinearMap.ext
      intro v
      rw [LinearMap.sum_apply]
      exact (b.sum_repr v).symm
    have h1 : M.map (p y x) ≫ 𝟙 (M.obj x) ≫ M.map (p x y) = 𝟙 (M.obj y) := by
      rw [Category.id_comp, ← M.map_comp, ← M.map_id]; exact congrArg _ (hs _ _ _ _)
    rw [NatTrans.id_app, ← h1, h0, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pr, inc]
  let im : ∀ {S T : OMA.S_mo_500562.Loc X k} (f : S ⟶ T), image (η.app S) ⟶ image (η.app T) :=
    fun {S T} f => image.map (Arrow.homMk (A.map f) (B.map f) (η.naturality f) :
      Arrow.mk (η.app S) ⟶ Arrow.mk (η.app T))
  have him : ∀ {S T : OMA.S_mo_500562.Loc X k} (f : S ⟶ T),
      im f ≫ image.ι (η.app T) = image.ι (η.app S) ≫ B.map f := fun {S T} f =>
    image.map_ι (Arrow.homMk (A.map f) (B.map f) (η.naturality f) :
      Arrow.mk (η.app S) ⟶ Arrow.mk (η.app T))
  have hid : 𝟙 (image (η.app M)) = ∑ i, im (pr i) ≫ im (inc i) := by
    rw [← cancel_mono (image.ι (η.app M)), Preadditive.sum_comp, Category.id_comp]
    have : ∀ i, (im (pr i) ≫ im (inc i)) ≫ image.ι (η.app M)
        = image.ι (η.app M) ≫ B.map (pr i ≫ inc i) := fun i => by
      rw [Category.assoc, him, ← Category.assoc, him, Category.assoc, B.map_comp]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Preadditive.comp_sum, ← B.map_sum, ← key,
      B.map_id, Category.comp_id]
  rw [IsZero.iff_id_eq_zero, ← (H n).map_id, hid, (H n).map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(H n).map_comp, (base n hn).eq_of_tgt ((H n).map (im (pr i))) 0, zero_comp]
