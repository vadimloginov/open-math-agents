import OMAStatements.S_mo_450827
import Mathlib

-- Problem: mo-450827
-- Upstream: https://mathoverflow.net/questions/450827
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_450827.main := by
  intro k A _ _ _ I p hker hnil
  have hI : I.IsMaximal := by
    rw [← hker]
    apply RingHom.ker_isMaximal_of_surjective
    exact fun x => ⟨algebraMap k A x, p.commutes x⟩
  have unique : ∀ J : Ideal A, J.IsMaximal → J = I := by
    intro J hJ
    apply Eq.symm
    apply hI.eq_of_le hJ.ne_top
    intro x hx
    obtain ⟨n, hn⟩ := hnil x hx
    exact hJ.isPrime.mem_of_pow_mem n (hn.symm ▸ J.zero_mem)
  let hloc := IsLocalRing.of_unique_max_ideal ⟨I, hI, unique⟩
  exact ⟨hloc, (IsLocalRing.eq_maximalIdeal hI).symm⟩
