import OMAStatements.S_mo_321785
import Mathlib

-- Problem: mo-321785
-- Upstream: https://mathoverflow.net/questions/321785
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory Limits


theorem OMA.solution : type_of% @OMA.S_mo_321785.main := by
  constructor
  · intro R _
    exact ⟨inferInstance, fun _ _ _ => inferInstance⟩
  let M := ModuleCat.of ℤ ℤ
  let f : M ⟶ M := ModuleCat.ofHom (LinearMap.id + LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  refine ⟨M, f, ?_⟩
  intro hp
  let F := forget (ModuleCat.{0} ℤ)
  let q := coequalizer.π f 0
  have hq : q.hom (2 : ℤ) = 0 := by
    have e : f ≫ q = 0 := (coequalizer.condition f 0).trans zero_comp
    have a := congrArg (fun p : M ⟶ coequalizer f 0 => p.hom (1 : ℤ)) e
    change q.hom ((1 : ℤ) + 1) = 0 at a
    exact a
  have eq : q.hom (3 : ℤ) = q.hom (1 : ℤ) := by
    rw [show (3 : ℤ) = 2 + 1 by decide, map_add, hq, zero_add]
  let k : F.obj M ⟶ ℤ := TypeCat.ofHom (fun x : ℤ => if x = 1 then 1 else 0)
  have hk : F.map f ≫ k = F.map (0 : M ⟶ M) ≫ k := by
    ext x
    change (if (x : ℤ) + x = 1 then (1 : ℤ) else 0) = 0
    have even : ∀ z : ℤ, z + z ≠ 1 := by intro z; omega
    exact if_neg (even x)
  have l := isColimitCoforkMapOfIsColimit F (coequalizer.condition f 0)
    (coequalizerIsCoequalizer f 0)
  obtain ⟨d, hd⟩ := Cofork.IsColimit.desc' l k hk
  have bad : k (3 : ℤ) = k (1 : ℤ) := by
    rw [← hd]
    exact congrArg (fun x => d x) eq
  change (0 : ℤ) = 1 at bad
  exact zero_ne_one bad
