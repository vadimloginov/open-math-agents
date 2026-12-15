import OMAStatements.S_mo_405874
import Mathlib

-- Problem: mo-405874
-- Upstream: https://mathoverflow.net/questions/405874
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_405874
open OMA.S_mo_405874

lemma obstruction (p D : Int) (I J : Int × Int × Int × Int)
    (hp : p > 0) (hD : D > 0)
    (hi : mat2Mul I I = mat2Id (-(D * D)))
    (hj : mat2Mul J J = mat2Id (-(p * (D * D))))
    (hk : mat2Mul I J = mat2Scale (-1) (mat2Mul J I)) : False := by
  obtain ⟨a,b,c,d⟩ := I
  obtain ⟨e,f,g,h⟩ := J
  have u := congrArg Prod.fst hi
  have v := congrArg Prod.fst hj
  have w := congrArg Prod.fst hk
  dsimp [mat2Mul, mat2Id, mat2Scale] at u v w
  have hb : b ≠ 0 := by
    intro he
    subst b
    nlinarith [mul_pos hD hD]
  have he : (f*a-b*e)^2 + f^2*(D*D) + b^2*(p*(D*D)) = 0 := by
    linear_combination f^2 * u + b^2 * v - b*f * w
  have ht : 0 < (f*a-b*e)^2 + f^2*(D*D) + b^2*(p*(D*D)) := by positivity
  exact ht.ne' he

lemma central (D : Int) (I Z : Int × Int × Int × Int)
    (hD : D > 0) (hz : mat2Mul Z Z = mat2Id (D * D))
    (hne : Z ≠ mat2Id D) (hi : mat2Mul I I = mat2Scale D Z) :
    Z = mat2Id (-D) := by
  obtain ⟨a,b,c,d⟩ := I
  obtain ⟨x,y,z,t⟩ := Z
  unfold Ne at hne
  simp only [mat2Mul, mat2Scale, mat2Id, Prod.mk.injEq] at hi hz hne ⊢
  obtain ⟨u,v,w,r⟩ := hi
  obtain ⟨s,j,k,l⟩ := hz
  have det : 0 ≤ x*t-y*z := by
    have eq : (a*d-b*c)^2 = D^2*(x*t-y*z) := by
      linear_combination (c*b+d*d)*u + D*x*r - (c*a+d*c)*v - D*y*w
    exact nonneg_of_mul_nonneg_right (eq ▸ sq_nonneg (a*d-b*c) :
      0 ≤ D^2*(x*t-y*z)) (by positivity)
  have tr : x+t ≠ 0 := by
    intro ht
    nlinarith [mul_pos hD hD, congrArg (x * ·) ht]
  have hy : y = 0 := (mul_eq_zero.mp (show y*(x+t) = 0 by linarith)).resolve_right tr
  have hz' : z = 0 := (mul_eq_zero.mp (show z*(x+t) = 0 by linarith)).resolve_right tr
  have xt : x = t := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (x-t)*(x+t) = 0 by linarith)).resolve_right tr)
  subst y z t
  have hx := mul_eq_zero.mp (show (x-D)*(x+D) = 0 by linarith)
  rcases hx with hx | hx
  · exact False.elim (hne ⟨sub_eq_zero.mp hx,rfl,rfl,sub_eq_zero.mp hx⟩)
  · exact ⟨by omega,rfl,rfl,by omega⟩

end OMA.Aux_mo_405874

open OMA.S_mo_405874 OMA.Aux_mo_405874

theorem OMA.solution : type_of% @OMA.S_mo_405874.main := by
  refine ⟨obstruction, ?_, ?_, ?_⟩
  · intro D I J Z hD hz hne hi hj hk
    have hZ := central D I Z hD hz hne hi
    subst Z
    apply obstruction 1 D I J (by decide) hD
    · simpa [mat2Scale, mat2Id] using hi
    · simpa [mat2Scale, mat2Id] using hj
    · simpa [mat2Scale, mat2Mul, mat2Id, ← mul_neg, hD.ne'] using hk
  · exact ⟨((0,1),(0,0),(0,0),(0,-1)), ((0,0),(1,0),(-1,0),(0,0)), by decide⟩
  · intro p
    refine ⟨fun (a,b,c,d) => (-b,a,-d,c), fun (a,b,c,d) => (-p*c,p*d,a,-b), ?_⟩
    simp [vec4Scale]
