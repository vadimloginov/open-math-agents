import OMAStatements.S_mo_371697
import Mathlib

-- Problem: mo-371697
-- Upstream: https://mathoverflow.net/questions/371697
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory DualNumber


theorem OMA.solution : type_of% @OMA.S_mo_371697.main := by
  intro A B _ _ _ _ f hf
  have hsurj : Function.Surjective (OMA.S_mo_371697.compare f) := by
    rintro ⟨⟨a, z⟩, hz⟩
    obtain ⟨y, hy⟩ := hf z.snd
    refine ⟨(a, y), ?_⟩
    apply Subtype.ext
    change ((a, (f a, f y)) : A × B[ε]) = (a, z)
    have h1 : f a = z.fst := hz
    rw [h1, hy]
    rfl
  refine ⟨hsurj, ?_⟩
  intro F hF U V r s q c hglue x HA HB restrict classA classB hB hinv hres h
  obtain ⟨z, i, rfl⟩ := hB h
  obtain ⟨p, a, b, hab⟩ := hglue x z i
  obtain ⟨d, ⟨e⟩⟩ := hF _ (OMA.S_mo_371697.compare f) hsurj (by
    intro u v hu hv
    have hu1 : u.fst = 0 := congrArg (fun w => w.1.1) hu
    have hv1 : v.fst = 0 := congrArg (fun w => w.1.1) hv
    apply TrivSqZeroExt.ext
    · simp [hu1]
    · simp [hu1, hv1]) p
  refine ⟨classA d (U.mapIso e ≪≫ a), ?_⟩
  rw [hres]
  apply hinv _ _ _ _ (V.mapIso e ≪≫ b)
  ext
  have nat := c.hom.naturality e.hom
  have hab' := congrArg Iso.hom hab
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp] at hab' ⊢
  simp only [Functor.comp_map] at nat
  rw [Category.assoc, hab', ← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ r.map a.hom) nat
