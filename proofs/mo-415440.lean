import OMAStatements.S_mo_415440
import Mathlib

-- Problem: mo-415440
-- Upstream: https://mathoverflow.net/questions/415440
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_415440.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    constructor
    · rw [← Abelianization.ker_of P]
      constructor
      · intro h
        have trivialOf (x : P) : Abelianization.of x = 1 :=
          MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top x)
        constructor
        intro a b
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator P) a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator P) b
        exact (trivialOf x).trans (trivialOf y).symm
      · intro hs
        exact top_unique fun x _ => MonoidHom.mem_ker.mpr (hs.elim _ _)
    · intro h A _ φ
      ext x
      exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker φ
        (h.symm ▸ Subgroup.mem_top x))
  · intro P G Q H _ _ _ _ i q h α
    ext x
    have hx : i x ∈ q.ker := by rw [← h]; exact ⟨x, rfl⟩
    change α (q (i x)) = 1
    rw [MonoidHom.mem_ker.mp hx, map_one]
  · intro P G Q _ _ _ i q hi h
    rw [← h]
    exact ⟨MonoidHom.ofInjective hi⟩
  · intro A B C D E F G H I J _ _ _ _ _ _ _ _ _ _
      f g h k f' g' h' k' α β γ δ ε r s t u v w a b c d ha hb hd he
    apply MonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      f g h k f' g' h' k' α β γ δ ε a.symm b.symm c.symm d.symm
      _ _ _ _ _ _ ha hb hd he
    all_goals
      rw [MonoidHom.mulExact_iff]
      symm
      assumption
