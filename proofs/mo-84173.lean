import OMAStatements.S_mo_84173
import Mathlib

-- Problem: mo-84173
-- Upstream: https://mathoverflow.net/questions/84173
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_84173

theorem OMA.solution : type_of% @OMA.S_mo_84173.main := by
  intro A inst X Y P Q px py qx qy pq
  have zero (D : RingDeriv A) : D.toFun 0 = 0 := by
    simpa using (D.map_add 0 0)
  have sub (D : RingDeriv A) (a b : A) :
      D.toFun (a - b) = D.toFun a - D.toFun b := by
    rw [eq_sub_iff_add_eq, ← D.map_add, sub_add_cancel]
  refine ⟨?_, ?_, ?_⟩
  · intro f g
    unfold nhBracket
    ring
  · intro f g h
    simp only [nhBracket, RingDeriv.map_mul]
    ring
  suffices jac : ∀ f g h : A,
      nhBracket X Y P Q (nhBracket X Y P Q f g) h +
      nhBracket X Y P Q (nhBracket X Y P Q g h) f +
      nhBracket X Y P Q (nhBracket X Y P Q h f) g =
      (Y.toFun (X.toFun f) - X.toFun (Y.toFun f)) *
        (P.toFun g * Q.toFun h - Q.toFun g * P.toFun h) +
      (Y.toFun (X.toFun g) - X.toFun (Y.toFun g)) *
        (P.toFun h * Q.toFun f - Q.toFun h * P.toFun f) +
      (Y.toFun (X.toFun h) - X.toFun (Y.toFun h)) *
        (P.toFun f * Q.toFun g - Q.toFun f * P.toFun g) by
    refine ⟨jac, ?_⟩
    intro a b pa pb qa qb xa xb ya yb
    constructor
    · intro j f
      specialize j f a b
      rw [jac] at j
      symm
      simpa [pa, pb, qa, qb, xa, xb, ya, yb, zero, sub_eq_zero] using j
    · intro comm f g h
      rw [jac]
      simp [comm]
  intro f g h
  simp only [nhBracket, sub, RingDeriv.map_add, RingDeriv.map_mul, px, py, qx, qy, pq]
  ring
