import OMAStatements.S_mo_52516
import Mathlib

-- Problem: mo-52516
-- Upstream: https://mathoverflow.net/questions/52516
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_52516.main := by
  let i : ℤ →+ ℂ :=
    { toFun := fun k => (2 * Real.pi * k : ℂ) * Complex.I
      map_zero' := by simp
      map_add' := by intros; simp only [Int.cast_add, mul_add, add_mul] }
  let p : Multiplicative ℂ →* ℂˣ :=
    { toFun := fun z => Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _)
      map_one' := by
        apply Units.ext
        exact Complex.exp_zero
      map_mul' := by
        intro x y
        apply Units.ext
        exact Complex.exp_add x.toAdd y.toAdd }
  refine ⟨i, p, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro a b h
    change (2 * Real.pi * a : ℂ) * Complex.I = (2 * Real.pi * b : ℂ) * Complex.I at h
    have hn : (2 * Real.pi : ℂ) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    exact_mod_cast mul_left_cancel₀ hn (mul_right_cancel₀ Complex.I_ne_zero h)
  · intro u
    exact ⟨Multiplicative.ofAdd (Complex.log u.val), Units.ext (Complex.exp_log u.ne_zero)⟩
  · intro z
    rw [Units.ext_iff]
    change Complex.exp z = 1 ↔ ∃ k : ℤ, (2 * Real.pi * k : ℂ) * Complex.I = z
    rw [Complex.exp_eq_one_iff]
    apply exists_congr
    intro k
    rw [eq_comm (a := z)]
    ring_nf
  · rintro ⟨s, hs⟩
    have h : s (-1) * s (-1) = 1 := by rw [← map_mul]; simp
    have hz := congrArg Multiplicative.toAdd h
    change (s (-1)).toAdd + (s (-1)).toAdd = 0 at hz
    rw [← two_mul] at hz
    have he : s (-1) = 1 := Multiplicative.toAdd.injective
      ((mul_eq_zero.mp hz).resolve_left (by norm_num))
    have hu := hs (-1)
    rw [he, map_one] at hu
    have hc : (1 : ℂ) = -1 := congrArg Units.val hu
    norm_num at hc
