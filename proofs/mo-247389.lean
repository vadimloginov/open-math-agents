import OMAStatements.S_mo_247389
import Mathlib

-- Problem: mo-247389
-- Upstream: https://mathoverflow.net/questions/247389
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_247389.main := by
  intro k R _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hI : OMA.S_mo_247389.thick R n ≠ ⊤ := by
      intro h
      have : OMA.S_mo_247389.thick R n ≤ maximalIdeal R :=
        le_trans (Ideal.pow_le_pow_right (by omega : 1 ≤ n + 1)) (by simp)
      exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ this))
    have : Nontrivial (R ⧸ OMA.S_mo_247389.thick R n) := Ideal.Quotient.nontrivial_iff.mpr hI
    have hl := IsLocalRing.of_surjective' (Ideal.Quotient.mk (OMA.S_mo_247389.thick R n))
      Ideal.Quotient.mk_surjective
    refine ⟨?_, hl⟩
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk (OMA.S_mo_247389.thick R n))
      Ideal.Quotient.mk_surjective
    have : IsNoetherianRing (R ⧸ OMA.S_mo_247389.thick R n) :=
      isNoetherianRing_iff.mpr <| isNoetherian_of_tower R <| inferInstance
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    have hm : (maximalIdeal R).map (Ideal.Quotient.mk (OMA.S_mo_247389.thick R n)) =
        maximalIdeal (R ⧸ OMA.S_mo_247389.thick R n) := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [sup_eq_left.mpr (le_maximalIdeal hI)]
    refine ⟨n + 1, ?_⟩
    rw [← hm, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  · intro A _ _ _
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rw [jacobson_eq_maximalIdeal _ bot_ne_top] at hn
    refine ⟨n, ?_⟩
    rw [OMA.S_mo_247389.thick, eq_bot_iff, ← Ideal.zero_eq_bot, ← hn]
    exact Ideal.pow_le_pow_right (by omega)
  · intro A _ _ _ n hA f
    constructor
    · intro hf
      have hk : OMA.S_mo_247389.thick R n ≤ RingHom.ker f := by
        rw [← Ideal.map_eq_bot_iff_le_ker, eq_bot_iff, ← hA, OMA.S_mo_247389.thick,
          OMA.S_mo_247389.thick, Ideal.map_pow]
        exact Ideal.pow_right_mono hf _
      refine ⟨Ideal.Quotient.liftₐ _ f (fun a ha => hk ha), ?_, ?_⟩
      · ext x; rfl
      · intro g hg
        apply Ideal.Quotient.algHom_ext
        rw [hg]; ext x; rfl
    · rintro ⟨g, hg, -⟩
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, ← hg]
      rw [mem_maximalIdeal, mem_nonunits_iff]
      apply IsNilpotent.not_isUnit
      refine ⟨n + 1, ?_⟩
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_pow, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx _), map_zero]
  · intro A B _ _ _ _ u n m h g
    ext x; rfl
