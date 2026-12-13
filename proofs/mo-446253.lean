import OMAStatements.S_mo_446253
import Mathlib

-- Problem: mo-446253
-- Upstream: https://mathoverflow.net/questions/446253
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨fun g => (isometry_add_right (b g)).comp (π g).isometry, ?_, ?_⟩
  · constructor
    · rintro ⟨act, _⟩ g h
      simpa only [map_zero, zero_add, add_comm (π g (b h))] using act g h 0
    · intro coc
      constructor
      · intro g h v
        rw [coc, map_mul, map_add]
        change π g (π h v) + (b g + π g (b h)) = _
        abel
      · intro v
        have h : b 1 = 0 := by
          have e := coc 1 1
          rw [one_mul, map_one] at e
          change b 1 = b 1 + b 1 at e
          exact add_left_cancel ((add_zero (b 1)).trans e).symm
        rw [h, add_zero, map_one]
        rfl
  · apply exists_congr
    intro v
    apply forall_congr'
    intro g
    rw [eq_sub_iff_add_eq, add_comm]
