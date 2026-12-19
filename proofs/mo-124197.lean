import OMAStatements.S_mo_124197
import Mathlib

-- Problem: mo-124197
-- Upstream: https://mathoverflow.net/questions/124197
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_124197

theorem OMA.solution : type_of% @OMA.S_mo_124197.main := by
  intro C Q1 Q2 P A B
  have lc : ∀ {i} (u v w : C.D i), C.mul u (C.mul v w) = C.mul v (C.mul u w) := by
    intro i u v w; rw [← C.assoc, C.comm u v, C.assoc]
  have h1 := C.base (i := y) (j := ya) (k := yc) (l := (true,true,false,true))
    (ij := rfl) (ik := rfl) rfl rfl rfl rfl (C.mul (C.up a ya rfl A) Q1)
  have h2 := C.base (i := y) (j := yb) (k := yc) (l := (true,false,true,true))
    (ij := rfl) (ik := rfl) rfl rfl rfl rfl (C.mul (C.up b yb rfl B) Q2)
  rw [C.tensor, h1, h2, C.assoc, C.proj, C.push rfl, C.tensor (i := yc) (j := (true,true,false,true))]
  have h3 := C.base (i := yc) (j := (true,false,true,true)) (k := (true,true,false,true))
    (l := full) (ij := rfl) (ik := rfl) rfl rfl rfl rfl
    (C.up yb (true,false,true,true) rfl (C.mul (C.up b yb rfl B) Q2))
  rw [h3, lc, C.proj, C.push rfl]
  rw [C.proj, C.push rfl]
  simp only [C.tensor, C.pull (i := a) (k := full) rfl, C.pull (i := b) (k := full) rfl,
    C.pull (i := ya) (k := full) rfl, C.pull (i := yb) (k := full) rfl,
    C.pull (i := yc) (k := full) rfl]
  have key : ∀ (b' q2 a' q1 p : C.D full), C.mul (C.mul b' q2) (C.mul (C.mul a' q1) p) =
      C.mul (C.mul (C.mul q1 q2) p) (C.mul a' b') := by
    intro b' q2 a' q1 p
    simp only [C.assoc]
    rw [lc b', lc b', lc b', C.comm b' p, lc a' q1, lc q2 q1, lc a' p]
  exact congrArg _ (key _ _ _ _ _)
