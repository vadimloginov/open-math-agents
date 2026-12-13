import OMAStatements.S_mo_499248
import Mathlib

-- Problem: mo-499248
-- Upstream: https://mathoverflow.net/questions/499248
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499248.main) := by
  intro h
  have vanish (s : OMA.S_mo_499248.GlobalSectionsO_neg1 ℚ) :
      s.val = (0, 0) := by
    apply Prod.ext
    · apply Polynomial.ext
      intro i
      simpa [show ¬ (i : ℤ) ≤ -1 by omega] using s.property (i : ℤ)
    · apply Polynomial.ext
      intro i
      have hn : ¬ 0 ≤ -1 - (i : ℤ) := by omega
      have hm : -1 - (i : ℤ) ≤ -1 := by omega
      have he : -1 - (-1 - (i : ℤ)) = i := by omega
      have hs := s.property (-1 - (i : ℤ))
      rw [if_neg hn, if_pos hm, he] at hs
      simpa using hs.symm
  obtain ⟨a, b, hab⟩ := (h ℚ inferInstance).exists_pair_ne
  exact hab (Subtype.ext ((vanish a).trans (vanish b).symm))
