import OMAStatements.S_mo_352598
import Mathlib

-- Problem: mo-352598
-- Upstream: https://mathoverflow.net/questions/352598
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_352598

theorem OMA.solution : type_of% @OMA.S_mo_352598.main := by
  have nc (lam : Wt) : IsNonCritical lam ↔ lam.1 ≠ -2 := by
    simp [IsNonCritical, bilin2, wtAdd, wtSmul, rho, delta]
    constructor
    · intro h
      specialize h 1 (by decide)
      omega
    · intro h m hm
      exact ⟨by omega, hm⟩
  have tr (m : Nat) (k l d : Int) :
      dotIterTrans m (k,l,d) =
      (k, l + 2 * (m : Int) * (k + 2),
       d - (m : Int) * m * (k + 2) - m * (l + 1)) := by
    have it (n : Nat) : iterTrans n (wtAdd (k,l,d) rho) =
        (k+2, l+1+2*(n : Int)*(k+2), d-(n : Int)*n*(k+2)-n*(l+1)) := by
      induction n with
      | zero => simp [iterTrans, wtAdd, rho]
      | succ n ih =>
        rw [iterTrans, ih]
        simp [refl0, refl1]
        constructor <;> ring
    unfold dotIterTrans
    rw [it]
    simp [wtSub, rho]
    ring
  refine ⟨⟨by decide, nc, ?_, tr, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨a,b,c⟩ ⟨x,y,z⟩
    simp [refl0, refl1, bilin2]
    constructor <;> ring
  · rintro ⟨k,l,d⟩ h m hm r eq
    rw [nc] at h
    change k ≠ -2 at h
    rw [tr] at eq
    have e := congrArg (fun w : Wt => w.2.1) eq
    simp [wtSub, wtSmul, delta] at e
    omega
  · intro m
    rw [tr]
    simp [wtSub, wtSmul, delta]
  · rintro k l hk ⟨a,b⟩ h
    simp only [singOp1, Prod.mk.injEq] at h
    have hb : (k+2)*b = 0 := by linear_combination h.1 + h.2
    have := (mul_eq_zero.mp hb).resolve_left (by omega)
    subst b
    simp at h
    simp [h]
  · rintro k l hk ⟨a,b,c,d,e,f⟩ h
    simp only [singOp2, Prod.mk.injEq] at h
    obtain ⟨A,B,C,D,E,F⟩ := h
    have hf : (2*k+4)*f = 0 := by linear_combination C + F
    have f0 := (mul_eq_zero.mp hf).resolve_left (by omega)
    subst f
    simp at C
    subst e
    simp only [mul_zero, add_zero] at B E
    have hb : (4*k+8)*b = 0 := by
      linear_combination A + D - (k-l)*B + (l+2)*E
    have b0 := (mul_eq_zero.mp hb).resolve_left (by omega)
    subst b
    simp at B E
    subst c
    subst d
    simp at A
    simp [A]
  · rw [nc]
    simp
  · exact ⟨(1,1), by decide⟩
  · refine ⟨(6,1,4,4,0,0), (-6,0,-6,-6,3,1), by decide, by decide, ?_⟩
    intro x y h
    simp [linComb6] at h
    omega
