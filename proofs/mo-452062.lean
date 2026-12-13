import OMAStatements.S_mo_452062
import Mathlib

-- Problem: mo-452062
-- Upstream: https://mathoverflow.net/questions/452062
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_452062.main := by
  intro k _ _
  have hn : IsNilpotent (DualNumber.eps : DualNumber k) :=
    ⟨2, DualNumber.eps_pow_two⟩
  have he : (DualNumber.eps : DualNumber k) ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : k) = 0 from congrArg snd h)
  refine ⟨fun _ => he hn.eq_zero, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have h := DFunLike.congr_fun hg DualNumber.eps
    change g 0 = DualNumber.eps at h
    exact he (h.symm.trans (map_zero g))
  · intro R _ _ f
    have hz : f DualNumber.eps = 0 := (hn.map f).eq_zero
    refine ⟨hz, f.comp (inlAlgHom k k k).toRingHom, ?_, ?_⟩
    · apply RingHom.ext
      intro x
      change f (inl x.fst) = f x
      calc
        _ = f (inl x.fst + inr x.snd) := by
          rw [map_add, DualNumber.inr_eq_smul_eps, ← inl_mul_eq_smul,
            map_mul, hz, mul_zero, add_zero]
        _ = f x := congrArg f x.inl_fst_add_inr_snd_eq
    · intro g hg
      apply RingHom.ext
      intro a
      exact DFunLike.congr_fun hg (inl a)
