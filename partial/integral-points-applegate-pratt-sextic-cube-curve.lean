import OMAStatements.S_integral_points_applegate_pratt_sextic_cube_curve
import Mathlib
-- ID: integral-points-applegate-pratt-sextic-cube-curve
-- UTC: 2026-12-23T21:25:27Z
-- SHA: 7f58c785b9f4454c116b8deccc66b7f2cdd49cb0
-- Model: GPT-6
-- These local restrictions leave infinitely many x, including all multiples of 91.
open OMA.S_integral_points_applegate_pratt_sextic_cube_curve

set_option maxHeartbeats 2000000 in
theorem OMA.partial_1 (x c : ℤ) (h : c ^ 3 = f x) :
    ((x : ZMod 7) = 0 ∨ (x : ZMod 7) = 3 ∨ (x : ZMod 7) = 4 ∨ (x : ZMod 7) = 5) ∧
    ((x : ZMod 13) ≠ 1 ∧ (x : ZMod 13) ≠ 3 ∧ (x : ZMod 13) ≠ 6 ∧
      (x : ZMod 13) ≠ 8 ∧ (x : ZMod 13) ≠ 12) := by
  unfold f at h
  constructor
  · have e := congrArg (Int.cast : ℤ → ZMod 7) h
    push_cast at e
    clear h
    generalize (x : ZMod 7) = a at *
    generalize (c : ZMod 7) = b at *
    revert a b
    decide +kernel
  · have e := congrArg (Int.cast : ℤ → ZMod 13) h
    push_cast at e
    clear h
    generalize (x : ZMod 13) = a at *
    generalize (c : ZMod 13) = b at *
    revert a b
    decide +kernel
