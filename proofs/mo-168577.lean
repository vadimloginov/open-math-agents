import OMAStatements.S_mo_168577
import Mathlib

-- Problem: mo-168577
-- Upstream: https://mathoverflow.net/questions/168577
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_168577

lemma lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℤ)
    (h : x = k * y) : y ≤ x := by
  have hk : 0 < (k : ℝ) := pos_of_mul_pos_left (h ▸ hx : 0 < (k : ℝ) * y) hy.le
  have hi : 0 < k := by exact_mod_cast hk
  have ho : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [h]
  exact le_mul_of_one_le_left hy.le ho

end OMA.Aux_mo_168577

open OMA.S_mo_168577 OMA.Aux_mo_168577

theorem OMA.solution : type_of% @OMA.S_mo_168577.main := by
  intro F P Q hp hq ha tr conjF gam hecke lat area
  have i0 := congrArg Complex.im (conjF 0)
  simp at i0
  have z : (F 0).im = 0 := by linarith
  have t := tr (-1/2)
  have s := tr (-1/3)
  have r := tr (-2/3)
  have w := tr (-1)
  norm_num at t s r w
  have g := gam (-8) 5 11 (-7) (by norm_num) (by norm_num) (1/2) (2/3)
    (by norm_num) (by norm_num)
  norm_num at g
  have h := hecke 0
  norm_num at h
  have c := congrArg Complex.re (conjF (1/3))
  norm_num at c
  rw [← r, ← w, s, t] at g
  rw [t] at h
  have gr := congrArg Complex.re g
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  norm_num at gr hr hi
  have u : (second F).re = -(5 * (F 0).re) / 2 := by
    unfold second
    norm_num
    linarith only [gr, hr, c]
  have v : (third F).re = -(5 * (F 0).re) / 2 := by
    unfold third
    norm_num
    linarith only [gr, hr, c]
  have i : (second F).im = -(third F).im := by
    unfold second third
    norm_num
    linarith only [hi, z]
  rw [u, v, i] at area
  have b : 0 < (third F).im := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [area]
  have eqQ : (third F).im = Q := by
    apply le_antisymm
    · obtain ⟨m,n,_,e⟩ := (lat (P/2) Q).mpr ⟨0,1,by simp,by simp⟩
      rw [i] at e
      apply lower hq b (n-m)
      rw [e, Int.cast_sub]
      ring
    · obtain ⟨m,n,_,e⟩ := (lat (third F).re (third F).im).mp ⟨0,1,by simp,by simp⟩
      exact lower b hq n e
  have a : 0 < 5 * (F 0).re := by positivity
  have eqP : 5 * (F 0).re = P := by
    apply le_antisymm
    · obtain ⟨m,n,e,y⟩ := (lat P 0).mpr ⟨1,0,by simp,by simp⟩
      -- The imaginary coordinate forces equal coefficients.
      rw [i] at y
      have mn : (m : ℝ) = n := by
        apply mul_right_cancel₀ b.ne'
        linarith only [y]
      rw [u, v, mn] at e
      apply lower hp a (-n)
      rw [e, Int.cast_neg]
      ring
    · obtain ⟨m,n,e,y⟩ := (lat (5 * (F 0).re) 0).mp
        ⟨-1,-1,by rw [u,v]; norm_num; ring,by rw [i]; simp⟩
      have hn : (n : ℝ) = 0 := (mul_eq_zero.mp y.symm).resolve_right hq.ne'
      rw [hn, zero_mul, add_zero] at e
      exact lower a hp m e
  rw [eqP] at u v
  rw [eqQ] at i
  have f : (F 0).re = P / 5 := by linarith only [eqP]
  refine ⟨f,z,u,i,v,eqQ,?_⟩
  unfold normalized
  rw [f,z,u,i,v,eqQ]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring
