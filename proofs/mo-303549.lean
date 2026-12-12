import OMAStatements.S_mo_303549
import Mathlib

-- Problem: mo-303549
-- Upstream: https://mathoverflow.net/questions/303549
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits TopologicalSpace OMA.S_mo_303549

namespace OMA.Aux_mo_303549
universe u

variable (X : TopCat.{u})

lemma localSite [Unique X] : (Opens.grothendieckTopology X).IsLocalSite where
  eq_top_of_mem S h := by
    have hx : (default : X) ∈ (⊤_ (Opens X)) :=
      leOfHom (terminal.from (⊤ : Opens X)) (show (default : X) ∈ (⊤ : Opens X) from trivial)
    obtain ⟨U, f, hf, hu⟩ := h default hx
    have g : (⊤_ (Opens X)) ≤ U := by
      intro x _
      rwa [Unique.eq_default x]
    apply Sieve.id_mem_iff_eq_top.mp
    exact (Subsingleton.elim (homOfLE g ≫ f) (𝟙 _)) ▸ S.downward_closed hf (homOfLE g)

lemma fullZero (F : X.Sheaf Coefficients.{u}) :
    IsZero (relativeCoefficients Set.univ F) := by
  let i : TopCat.of (Set.univ : Set X) ⟶ X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : X ⟶ TopCat.of (Set.univ : Set X) :=
    TopCat.ofHom ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩
  let G := (TopCat.Sheaf.pushforward Coefficients.{u} j).obj F
  let R := TopCat.Sheaf.pushforward Coefficients.{u} i
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction Coefficients.{u} i
  have hm : Mono (adj.unit.app (R.obj G)) :=
    ⟨fun {Z} a b h => by
      have t := congrArg (fun k => k ≫ (TopCat.Sheaf.pushforward Coefficients i).map (adj.counit.app G)) h
      simp only [Category.assoc, R, adj.right_triangle_components G] at t
      exact (Category.comp_id a).symm.trans (t.trans (Category.comp_id b))⟩
  exact isZero_kernel_of_mono (adj.unit.app (R.obj G))

noncomputable def emptyIso (F : X.Sheaf Coefficients.{u}) :
    relativeCoefficients ∅ F ≅ F := by
  let i : TopCat.of (∅ : Set X) ⟶ X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let G := (TopCat.Sheaf.pullback Coefficients.{u} i).obj F
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction Coefficients.{u} i
  have h : adj.unit.app F = 0 := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    have e : (Opens.map i).obj U.unop = ⊥ := by
      ext x
      exact x.property.elim
    exact (G.isTerminalOfEqEmpty e).hom_ext _ _
  change kernel (adj.unit.app F) ≅ F
  exact eqToIso (congrArg (fun f => kernel f) h) ≪≫ kernelZeroIsoSource

noncomputable def hzero (A : Set X) (F : X.Sheaf Coefficients.{u}) :
    relativeCohomology A F 0 ≅
      (Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}).obj
        (relativeCoefficients A F) := by
  let S := Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}
  letI : S.Additive := Functor.additive_of_preserves_binary_products _
  exact S.rightDerivedZeroIsoSelf.app _

lemma vanish (F : X.Sheaf Coefficients.{u}) :
    IsZero (relativeCohomology Set.univ F 0) := by
  let S := Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}
  let : S.Additive := Functor.additive_of_preserves_binary_products _
  exact (S.map_isZero (fullZero X F)).of_iso (hzero X _ F)

lemma nonzero [Unique X] : ¬ IsZero (relativeCohomology ∅ (constantComplex X) 0) := by
  let := localSite X
  let S := Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}
  let adj := constantSheafΓAdj (Opens.grothendieckTopology X) Coefficients.{u}
  let M := ModuleCat.of ComplexScalars.{u} ComplexScalars.{u}
  intro h
  have e : M ≅ relativeCohomology ∅ (constantComplex X) 0 :=
    asIso (adj.unit.app M) ≪≫ (S.mapIso (emptyIso X (constantComplex X))).symm ≪≫
      (hzero X _ _).symm
  have hs : Subsingleton ComplexScalars.{u} := ModuleCat.isZero_iff_subsingleton.mp (h.of_iso e)
  exact zero_ne_one (hs.elim 0 1)

lemma graded (M : Coefficients.{u}) (P Q : Submodule ComplexScalars.{u} M)
    (hp : P = ⊤) (hq : Q = ⊥)
    (hz : IsZero (ModuleCat.of ComplexScalars.{u} (P ⧸ Q.comap P.subtype))) :
    IsZero M := by
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz
  have key (x : M) : x = 0 := by
    let y : P := ⟨x, by simp [hp]⟩
    have hy : y ∈ Q.comap P.subtype := (Submodule.Quotient.mk_eq_zero _).mp
      (hs.elim (Submodule.Quotient.mk y) 0)
    change x ∈ Q at hy
    simpa [hq] using hy
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => (key x).trans (key y).symm⟩

end OMA.Aux_mo_303549

open OMA.Aux_mo_303549

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303549.main) := by
  intro h
  obtain ⟨E, page, conv⟩ := h (TopCat.of PUnit) (TopCat.of PUnit) ∅ Set.univ
    isClosed_empty isClosed_univ (𝟙 _) (fun _ _ => trivial)
  obtain ⟨F, _, ht, hb, gr⟩ := conv 0
  obtain ⟨e⟩ := page 0 0
  obtain ⟨g⟩ := gr 0 0 rfl
  apply nonzero (TopCat.of PUnit)
  exact graded _ _ _ ht hb ((vanish _ _).of_iso (g.symm ≪≫ e))
