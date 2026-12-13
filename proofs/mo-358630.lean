import OMAStatements.S_mo_358630
import Mathlib

-- Problem: mo-358630
-- Upstream: https://mathoverflow.net/questions/358630
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_358630
open CategoryTheory OMA.S_mo_358630
variable {G X D : Type} [Group G] [MulAction G X] [Category D]

def arr (g : G) (x y : X) (h : g • x = y) :
    (⟨x⟩ : ActionGpd G X) ⟶ ⟨y⟩ := ⟨g, h⟩

lemma transport (F : ActionGpd G X ⥤ D) (g : G) (x y z : X)
    (h : g • x = y) (e : y = z) :
    F.map (arr g x y h) ≫ eqToHom (congrArg (fun t => F.obj ⟨t⟩) e) =
      F.map (arr g x z (h.trans e)) := by
  subst z
  simp

def dataOf (F : ActionGpd G X ⥤ D) : EquivData G X D where
  obj x := F.obj ⟨x⟩
  act g x := F.map (arr g x _ rfl)
  act_one x := by
    have h := transport F 1 x x _ (one_smul G x) (one_smul G x).symm
    change F.map (𝟙 (⟨x⟩ : ActionGpd G X)) ≫ _ = _ at h
    rw [F.map_id, Category.id_comp] at h
    exact h.symm
  act_mul g k x := by
    rw [transport F g (k • x) _ _ rfl (mul_smul g k x).symm, ← F.map_comp]
    rfl

def funOf (d : EquivData G X D) : ActionGpd G X ⥤ D where
  obj a := d.obj a.val
  map := fun ⟨g, h⟩ => d.act g _ ≫ eqToHom (congrArg d.obj h)
  map_id a := by
    change d.act 1 a.val ≫ eqToHom _ = _
    rw [d.act_one, eqToHom_trans]
    rfl
  map_comp := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨k, hk⟩ ⟨g, hg⟩
    change k • x = y at hk
    change g • y = z at hg
    subst z
    subst y
    change d.act (g * k) x ≫ eqToHom _ =
      (d.act k x ≫ eqToHom _) ≫ d.act g (k • x) ≫ eqToHom _
    simp [d.act_mul]

lemma leftInv (F : ActionGpd G X ⥤ D) : funOf (dataOf F) = F := by
  refine CategoryTheory.Functor.ext (F := funOf (dataOf F)) (G := F) (fun _ => rfl) ?_
  rintro ⟨x⟩ ⟨y⟩ ⟨g, h⟩
  change g • x = y at h
  subst y
  simp [funOf, dataOf, arr]
  exact (Category.id_comp _).symm

lemma rightInv (d : EquivData G X D) : dataOf (funOf d) = d := by
  cases d
  simp [dataOf, funOf, arr]

end OMA.Aux_mo_358630

open CategoryTheory OMA.S_mo_358630 OMA.Aux_mo_358630

theorem OMA.solution : type_of% @OMA.S_mo_358630.main := by
  constructor
  · intro G X D _ _ _
    exact ⟨⟨dataOf, funOf, leftInv, rightInv⟩⟩
  intro G X _ _
  constructor
  · intro he g x h
    have e : arr g x x h = arr (1 : G) x x (one_smul G x) :=
      (quotFunctor G X).map_injective (Subsingleton.elim _ _)
    exact congrArg (fun f : {k : G // k • x = x} => f.val) e
  intro free
  constructor
  · constructor
    rintro ⟨x⟩ ⟨y⟩ ⟨g, hg⟩ ⟨k, hk⟩ _
    change g • x = y at hg
    change k • x = y at hk
    have h := free (k⁻¹ * g) x (by rw [mul_smul, hg, ← hk, inv_smul_smul])
    exact Subtype.ext (inv_mul_eq_one.mp h).symm
  · constructor
    intro a b f
    have h : Quotient.mk (MulAction.orbitRel G X) b.val =
        Quotient.mk (MulAction.orbitRel G X) a.val := (Discrete.eq_of_hom f).symm
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact ⟨arr g a.val b.val hg, Subsingleton.elim _ _⟩
  · constructor
    rintro ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩
