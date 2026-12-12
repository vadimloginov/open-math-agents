import OMAStatements.S_mo_312339
import Mathlib

-- Problem: mo-312339
-- Upstream: https://mathoverflow.net/questions/312339
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_312339.main := by
  intro B _ σ d c hinv hodd hprod hc hdc hsquare
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [hsquare, hsquare, hsquare]
    noncomm_ring
  · intro b
    rw [← hsquare, hsquare (d b)]
  · intro α hα
    dsimp only
    have heven : σ (c + d α + α * α) = c + d α + α * α := by
      rw [map_add, map_add, hc, hodd, map_mul, hα, map_neg, neg_neg, neg_mul_neg]
    refine ⟨?_, ?_, heven, ?_, ?_⟩
    · intro x
      rw [map_sub, map_add, hodd, map_mul, map_mul, hinv, hα]
      noncomm_ring
    · intro a b
      rw [hprod, map_mul]
      noncomm_ring
    · rw [heven, map_add, map_add, hdc, hsquare, hprod, hα]
      noncomm_ring
    · intro b
      rw [map_sub, map_add, hsquare, hprod, hprod, map_sub, map_add, hodd,
        map_mul, map_mul, hα, hinv]
      noncomm_ring
