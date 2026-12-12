import OMAStatements.S_mo_390468
import Mathlib

-- Problem: mo-390468
-- Upstream: https://mathoverflow.net/questions/390468
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_390468.main := by
  intro G H _ _ Z₁ Z₂ h₁ h₂ θ N iG iH
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨g, h⟩
    exact Prod.ext ((h₁ z.2).comm g).symm
      (((Subgroup.center H).inv_mem (h₂ (θ z).2)).comm h).symm
  · intro a b hab
    have hm : (a⁻¹ * b, (1 : H)) ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change iG (a⁻¹ * b) = 1
      rw [map_mul, map_inv, hab, inv_mul_cancel]
    obtain ⟨z, hz⟩ := hm
    have he : θ z = θ 1 := by
      rw [map_one]
      apply Subtype.ext
      simpa using (congrArg Prod.snd hz).symm
    rw [θ.injective he] at hz
    exact inv_mul_eq_one.mp (congrArg Prod.fst hz)
  · intro a b hab
    have hm : ((1 : G), a⁻¹ * b) ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change iH (a⁻¹ * b) = 1
      rw [map_mul, map_inv, hab, inv_mul_cancel]
    obtain ⟨z, hz⟩ := hm
    have he : z = 1 := Subtype.ext (congrArg Prod.fst hz).symm
    rw [he] at hz
    apply inv_mul_eq_one.mp
    simpa using congrArg Prod.snd hz
  · intro g h
    change QuotientGroup.mk' N (g, 1) * QuotientGroup.mk' N (1, h) =
      QuotientGroup.mk' N (1, h) * QuotientGroup.mk' N (g, 1)
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp
