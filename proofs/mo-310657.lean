import OMAStatements.S_mo_310657
import Mathlib

-- Problem: mo-310657
-- Upstream: https://mathoverflow.net/questions/310657
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_310657
open OMA.S_mo_310657

lemma product (a b c d e f : Int) :
    matVec6 M71 (a,b,c,d,e,f) =
      (4*a+3*b+3*c+3*d+3*e+3*f,
       3*a+4*b+3*c+3*d+3*e+3*f,
       3*a+3*b+4*c+3*d+3*e+3*f,
       3*a+3*b+3*c+4*d+3*e+3*f,
       3*a+3*b+3*c+3*d+4*e+3*f,
       3*a+3*b+3*c+3*d+3*e+5*f) := by
  rfl

lemma form (a b c d e f : Int) :
    quad71 (a,b,c,d,e,f) =
      a*a+b*b+c*c+d*d+e*e+2*(f*f)+3*((a+b+c+d+e+f)*(a+b+c+d+e+f)) := by
  simp only [quad71, product]
  ring

end OMA.Aux_mo_310657

open OMA.S_mo_310657 OMA.Aux_mo_310657 in
theorem OMA.solution : type_of% @OMA.S_mo_310657.main := by
  refine ⟨by decide, ?_, ?_, ⟨?_, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
  · intro i j
    cases i <;> cases j <;> decide
  · rintro ⟨a,b,c,d,e,f⟩
    refine ⟨form a b c d e f, ?_, ?_⟩
    · rw [form]
      have ha := mul_self_nonneg a
      have hb := mul_self_nonneg b
      have hc := mul_self_nonneg c
      have hd := mul_self_nonneg d
      have he := mul_self_nonneg e
      have hf := mul_self_nonneg f
      have hs := mul_self_nonneg (a+b+c+d+e+f)
      omega
    · rw [form]
      constructor
      · intro h
        have ha := mul_self_nonneg a
        have hb := mul_self_nonneg b
        have hc := mul_self_nonneg c
        have hd := mul_self_nonneg d
        have he := mul_self_nonneg e
        have hf := mul_self_nonneg f
        have hs := mul_self_nonneg (a+b+c+d+e+f)
        simp only [Prod.mk.injEq]
        repeat' first | constructor | apply mul_self_eq_zero.mp; omega
      · rintro h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
        decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · rintro ⟨a,b,c,d,e,f⟩
    constructor
    · rintro ⟨⟨u,v,w,x,y,z⟩, h⟩
      refine ⟨u+v+w+x+y+z, ?_⟩
      rw [← h, product]
      unfold phi71
      ring
    · rintro ⟨k,h⟩
      refine ⟨(a-3*k,b-3*k,c-3*k,d-3*k,e-3*k,16*k-(a+b+c+d+e)), ?_⟩
      simp only [phi71] at h
      simp only [product, Prod.mk.injEq]
      omega
  · intro i v
    cases i <;> rfl
