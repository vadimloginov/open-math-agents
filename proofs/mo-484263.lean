import OMAStatements.S_mo_484263
import Mathlib

-- Problem: mo-484263
-- Upstream: https://mathoverflow.net/questions/484263
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_484263.main := by
  intro G _ n
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩
  · intro H _ φ h
    have hk : (powMonoidHom n : G →* G).range ≤ φ.ker := by
      rintro _ ⟨g, rfl⟩
      change φ (g ^ n) = 1
      rw [map_pow, h]
    refine ⟨QuotientGroup.lift _ φ hk, fun _ => rfl, ?_⟩
    intro ψ hψ
    apply QuotientGroup.monoidHom_ext
    exact MonoidHom.ext hψ
  · intro K _ N
    refine ⟨QuotientGroup.map _ _ N ?_, fun _ => rfl⟩
    rintro _ ⟨g, rfl⟩
    exact ⟨N g, (map_pow N g n).symm⟩
