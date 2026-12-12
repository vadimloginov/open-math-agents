import OMAStatements.S_mo_370003
import Mathlib

-- Problem: mo-370003
-- Upstream: https://mathoverflow.net/questions/370003
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_370003
open OMA.S_mo_370003

variable {G A : Type*} [Group G] [CommGroup A]

theorem ext {s t : NormCocycle G A} (h : ∀ p, s.toFun p = t.toFun p) : s = t := by
  cases s
  cases t
  exact congrArgFunAux (funext h)
where
  congrArgFunAux {f g : G × G → A} {a b c d e i}
      (h : f = g) : (NormCocycle.mk f a b c) = (NormCocycle.mk g d e i) := by
    cases h
    rfl

def unitC : NormCocycle G A where
  toFun _ := 1
  cocycle _ _ _ := rfl
  one_left _ := rfl
  one_right _ := rfl

def prodC (s t : NormCocycle G A) : NormCocycle G A where
  toFun p := s.toFun p * t.toFun p
  cocycle g h k := by
    rw [mul_mul_mul_comm, s.cocycle, t.cocycle, mul_mul_mul_comm]
  one_left g := by simp [s.one_left, t.one_left]
  one_right g := by simp [s.one_right, t.one_right]

def invC (s : NormCocycle G A) : NormCocycle G A where
  toFun p := (s.toFun p)⁻¹
  cocycle g h k := by rw [← mul_inv, ← mul_inv, s.cocycle]
  one_left g := by simp [s.one_left]
  one_right g := by simp [s.one_right]

abbrev cocycleGroup (G A : Type*) [Group G] [CommGroup A] : CommGroup (NormCocycle G A) where
  one := unitC
  mul := prodC
  inv := invC
  mul_assoc _ _ _ := ext fun _ => mul_assoc _ _ _
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  inv_mul_cancel _ := ext fun _ => inv_mul_cancel _
  mul_comm _ _ := ext fun _ => mul_comm _ _

abbrev buildGroup {X : Type*} (e : X) (m : X → X → X) (v : X → X)
    (l : ∀ x, m e x = x) (r : ∀ x, m x e = x) (i : ∀ x, m (v x) x = e)
    (a : ∀ x y z, m (m x y) z = m x (m y z)) : Group X where
  one := e
  mul := m
  inv := v
  one_mul := l
  mul_one := r
  inv_mul_cancel := i
  mul_assoc := a

abbrev twisted (s : NormCocycle G A) : Group (A × G) :=
  buildGroup (1, 1)
    (fun x y => (x.1 * y.1 * s.toFun (x.2, y.2), x.2 * y.2))
    (fun x => ((x.1 * s.toFun (x.2⁻¹, x.2))⁻¹, x.2⁻¹))
    (by rintro ⟨a,g⟩; simp [s.one_left])
    (by rintro ⟨a,g⟩; simp [s.one_right])
    (by rintro ⟨a,g⟩; simp [mul_assoc])
    (by
    rintro ⟨a,g⟩ ⟨b,h⟩ ⟨c,k⟩
    apply Prod.ext
    · change a * b * s.toFun (g,h) * c * s.toFun (g*h,k) =
        a * (b * c * s.toFun (h,k)) * s.toFun (g,h*k)
      rw [mul_right_comm (a*b), mul_assoc (a*b*c), s.cocycle]
      ac_rfl
    · exact mul_assoc g h k)

end OMA.Aux_mo_370003

theorem OMA.solution : type_of% @OMA.S_mo_370003.main := by
  intro G A _ _
  exact ⟨⟨OMA.Aux_mo_370003.cocycleGroup G A, fun _ _ => rfl, fun _ _ _ _ => rfl⟩,
    fun s => ⟨OMA.Aux_mo_370003.twisted s, rfl, fun _ _ _ _ => rfl⟩⟩
