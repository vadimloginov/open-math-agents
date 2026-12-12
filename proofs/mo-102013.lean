import OMAStatements.S_mo_102013
import Mathlib

-- Problem: mo-102013
-- Upstream: https://mathoverflow.net/questions/102013
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_102013

namespace OMA.Aux_mo_102013

instance (C : CommRingData) : CommRing C.R :=
  letI : Add C.R := ⟨C.add⟩
  letI : Mul C.R := ⟨C.mul⟩
  letI : Neg C.R := ⟨C.neg⟩
  letI : Zero C.R := ⟨C.zero⟩
  letI : One C.R := ⟨C.one⟩
  CommRing.ofMinimalAxioms C.add_assoc C.zero_add
    (fun a => (C.add_comm _ _).trans (C.add_neg_cancel a))
    C.mul_assoc C.mul_comm C.one_mul C.left_distrib

lemma cm (C : CommRingData) : C.mul = fun a b : C.R => a * b := rfl
lemma ca (C : CommRingData) : C.add = fun a b : C.R => a + b := rfl
lemma cn (C : CommRingData) : C.neg = fun a : C.R => -a := rfl
lemma co (C : CommRingData) : C.one = (1 : C.R) := rfl
lemma cz (C : CommRingData) : C.zero = (0 : C.R) := rfl

variable {R : Type} [CommRing R]

lemma liftChart (x y z u : R) (h : x*x = y*z) (hu : y*u = 1) :
    y*(x*u) = x ∧ y*((x*u)*(x*u)) = z := by
  have e : y*(x*u) = x := by linear_combination x * hu
  refine ⟨e, ?_⟩
  rw [← mul_assoc, e, ← mul_assoc, h]
  linear_combination z * hu

lemma overlap (y s t : R) (h : s*t = 1) :
    y*(t*t)*s = y*t ∧ y*(t*t)*(s*s) = y := by
  have e : y*(t*t)*s = y*t := by linear_combination y*t*h
  refine ⟨e, ?_⟩
  rw [← mul_assoc, e]
  linear_combination y*h

end OMA.Aux_mo_102013

open OMA.Aux_mo_102013

theorem OMA.solution : type_of% @OMA.S_mo_102013.main := by
  intro C
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y z
    refine ⟨C.add_neg_cancel x, ?_⟩
    constructor
    · intro h
      simpa [mat2Mul, sl2Mat, OnNilpCone2, cm, ca, cn, cz, ← sub_eq_add_neg,
        sub_eq_zero] using h 0 0
    · intro h i j
      simp only [OnNilpCone2, cm] at h
      fin_cases i <;> fin_cases j <;>
        simp [mat2Mul, sl2Mat, cm, ca, cn, cz, h, mul_comm]
  · intro y t
    constructor
    · simp only [OnNilpCone2, cm, cn]
      ring
    · intro i
      fin_cases i <;> simp [mat2Vec, sl2Mat, cm, ca, cn, cz, co]
      ring
  · intro z s
    constructor
    · simp only [OnNilpCone2, cm, cn]
      ring
    · intro i
      fin_cases i <;> simp [mat2Vec, sl2Mat, cm, ca, cn, cz, co]
      ring
  · intro y z s t h
    simp only [springerProj0, springerProj1, cm, cn, co] at *
    have e := overlap y s t h
    constructor
    · constructor
      · rintro rfl
        exact e.2.symm
      · rintro rfl
        exact (overlap z t s ((mul_comm t s).trans h)).2.symm
    · rintro rfl
      rw [e.2, e.1]
  · intro y t
    simp [springerProj0, InBl0ChartY, cm, cn]
  · rintro x y z X Z ⟨rfl, rfl, rfl⟩
    simp [springerProj0, OnNilpCone2, cm, cn]
    ring
  · intro z s
    simp [springerProj1, InBl0ChartZ, cm, cn]
  · rintro x y z X Y ⟨rfl, rfl, rfl⟩
    simp [springerProj1, OnNilpCone2, cm, cn]
    ring
  · rintro x y z Y Z ⟨rfl, rfl, h⟩
    simp only [OnNilpCone2, InBl0ChartY, InBl0ChartZ, cm, co] at *
    refine ⟨?_, ⟨?_, ?_, trivial⟩, ⟨?_, ?_, trivial⟩⟩
    · linear_combination -x*x*h
    · linear_combination -x*h
    · linear_combination -x*Z*h
    · linear_combination -x*h
    · linear_combination -x*Y*h
  · intro y t
    simp only [springerProj0, Prod.mk.injEq, cm, cn, cz]
    exact ⟨fun h => h.2.1, by rintro rfl; simp⟩
  · intro z s
    simp only [springerProj1, Prod.mk.injEq, cm, cn, cz]
    exact ⟨fun h => h.2.2, by rintro rfl; simp⟩
  · intro x y z u h hu
    simp only [OnNilpCone2, springerProj0, cm, cn, co, Prod.mk.injEq] at *
    obtain ⟨e, f⟩ := liftChart x y z u h hu
    refine ⟨by simp [e, f], ?_⟩
    rintro a t ⟨ha, rfl, _⟩
    refine ⟨rfl, ?_⟩
    rw [← ha]
    linear_combination -t*hu
  · intro x y z u h hu
    simp only [OnNilpCone2, springerProj1, cm, cn, co, Prod.mk.injEq] at *
    obtain ⟨e, f⟩ := liftChart x z y u (h.trans (mul_comm y z)) hu
    refine ⟨by simp [e, f], ?_⟩
    rintro a t ⟨ha, _, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [← ha]
    linear_combination -t*hu
  · intro x y z u h hu
    simp only [OnNilpCone2, cm, cn, co, neg_mul_neg] at *
    have hy : y*(z*(u*u)) = 1 := by
      rw [← mul_assoc, ← h, mul_mul_mul_comm, hu, one_mul]
    have hz : z*(y*(u*u)) = 1 := by rw [mul_left_comm, hy]
    refine ⟨hy, hz, ?_, (liftChart x y z _ h hy).2.symm⟩
    rw [mul_mul_mul_comm, h, mul_comm y z, mul_mul_mul_comm z y, hz, hy, one_mul]
  · have distinct (a b : C.R) (hne : a ≠ b) (l : C.R)
        (h : ∀ i, sl3FlagLine C a i = C.mul l (sl3FlagLine C b i)) : False := by
      have hl : (1 : C.R) = l := by simpa [sl3FlagLine, cm, co] using h 0
      apply hne
      simpa [sl3FlagLine, cm, ← hl] using h 1
    refine ⟨?_, ?_, ?_, distinct, ?_⟩
    · simp [sl3MinNilp, ca, cz]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3Mul, sl3MinNilp, ca, cm, cz]
    · intro a
      refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
        simp [mat3Vec, sl3MinNilp, sl3FlagLine, ca, cm, cn, co, cz]
    · intro h
      refine ⟨h, distinct _ _ (Ne.symm h), ?_⟩
      intro Z hZ i j
      exact (C.one_mul _).symm.trans (hZ i j).symm
  · intro S m k g v f u reg hf hv
    simp only [cm, co, OMA.S_mo_102013.IsRegular] at *
    constructor
    · intro i
      rw [hf k, hf i]
      linear_combination g*u i*hv
    · intro r hr i
      apply reg
      have e := hr i
      rw [hf k, hf i] at e
      linear_combination v*e - g*r i*hv
