import OMAStatements.S_mo_238110
import Mathlib

-- Problem: mo-238110
-- Upstream: https://mathoverflow.net/questions/238110
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_238110.main := by
  intro g hg A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ f0 f1 δ f2 f3 hA hd h1 hδ h2 h3 hs hb
  have z1 (x : B) : f1 x = 0 := by
    apply hb.1
    rw [map_zero, ← LinearMap.mem_ker, hδ]
    exact ⟨x, rfl⟩
  have zB (x : B) : x = 0 := by
    have hx : x ∈ LinearMap.range f0 := h1 ▸ (show x ∈ LinearMap.ker f1 from z1 x)
    obtain ⟨a, rfl⟩ := hx
    rw [Subsingleton.elim a 0, map_zero]
  have : Subsingleton B := ⟨fun x y => (zB x).trans (zB y).symm⟩
  have nd : δ ≠ 0 := by
    intro hz
    have zD (x : D) : x = 0 := by
      obtain ⟨c, rfl⟩ := hb.2 x
      rw [hz, LinearMap.zero_apply]
    have : Subsingleton D := ⟨fun x y => (zD x).trans (zD y).symm⟩
    have h : Module.finrank ℂ D = 0 := Module.finrank_zero_of_subsingleton
    omega
  have z2 : f2 = 0 := by
    ext x
    rw [LinearMap.zero_apply, ← LinearMap.mem_ker, h2]
    exact hb.2 x
  refine ⟨inferInstance, Module.finrank_zero_of_subsingleton, nd, ?_, z2, ?_, hs⟩
  · rintro ⟨s, he⟩
    apply nd
    ext x
    have hx : f1 (s x) = x := LinearMap.congr_fun he x
    rw [← hx, z1, map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.ker_eq_bot, h3, z2, LinearMap.range_zero]
