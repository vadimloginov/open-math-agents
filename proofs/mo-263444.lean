import OMAStatements.S_mo_263444
import Mathlib

-- Problem: mo-263444
-- Upstream: https://mathoverflow.net/questions/263444
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_263444.main := by
  intro p hp K _ _ V q hq hk hs
  rintro ⟨f, hf, he⟩
  let i : Fin (p - 1) := ⟨0, by omega⟩
  let g : V →ₗ[K] V :=
    { toFun := fun v => q (f v i)
      map_add' := by intros; rw [map_add, Pi.add_apply, map_add]
      map_smul' := by
        intro a v
        rw [he, Pi.smul_apply, smul_eq_mul, hq]
        rfl }
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨x, rfl⟩ := hs w
    obtain ⟨v, hv⟩ := hf (fun _ => x)
    exact ⟨v, by change q (f v i) = q x; rw [hv]⟩
  have hi := LinearMap.injective_iff_surjective.mpr hg
  obtain ⟨v, hv⟩ := hf (fun _ => 1)
  have hz : v = 0 := by
    apply hi
    rw [map_zero]
    change q (f v i) = 0
    rw [hv]
    exact (hk 1).mpr ⟨1, one_pow p⟩
  rw [hz, map_zero] at hv
  exact zero_ne_one (congrFun hv i : (0 : K) = 1)
