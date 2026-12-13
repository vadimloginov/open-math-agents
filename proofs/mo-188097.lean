import OMAStatements.S_mo_188097
import Mathlib

-- Problem: mo-188097
-- Upstream: https://mathoverflow.net/questions/188097
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_188097

theorem OMA.solution : type_of% @OMA.S_mo_188097.main := by
  intro g s w h
  constructor
  · intro b j y hy
    let a := eigenExp s w b j
    let C := ∏ i ∈ Finset.univ.erase j, y i ^ eigenExp s w b i
    have H : (fun u => eigenFn s w b (Function.update y j u)) =
        fun u : ℝ => C * u ^ a := by
      funext u
      unfold eigenFn
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have E := congrFun H (y j)
    simp only [Function.update_eq_self] at E
    have P : y j ^ (a - 1 - 1) * y j ^ 2 = y j ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hy j)]
      norm_num
      ring_nf
    have A : a * (1 - a) =
        (s j - (w j : ℝ) / 2) * (1 - (s j - (w j : ℝ) / 2)) := by
      unfold a eigenExp
      split <;> ring
    rw [H, E, ← A]
    simp only [deriv_const_mul_field, Real.deriv_rpow_const]
    calc
      _ = a * (1 - a) * (C * (y j ^ (a - 1 - 1) * y j ^ 2)) := by ring
      _ = _ := by rw [P]
  · intro c hc
    let G := Multiplicative (Fin g → ℝ)
    let F : (Fin g → Bool) → G →* ℝ := fun b =>
      { toFun := fun x => Real.exp (∑ i, x.toAdd i * eigenExp s w b i)
        map_one' := by simp
        map_mul' := by
          intro x y
          have hm : Multiplicative.toAdd (x * y) = x.toAdd + y.toAdd := rfl
          simp [hm, add_mul, Finset.sum_add_distrib, Real.exp_add] }
    have inj : Function.Injective F := by
      intro b d eq
      funext j
      have e := DFunLike.congr_fun eq
        (Multiplicative.ofAdd (fun i => if i = j then (1 : ℝ) else 0))
      simp [F, ite_mul] at e
      have hj := h j
      unfold eigenExp at e
      cases hb : b j <;> cases hd : d j <;> simp [hb, hd] at e ⊢ <;>
        exfalso <;> apply hj <;> linarith
    apply Fintype.linearIndependent_iff.mp
      ((linearIndependent_monoidHom G ℝ).comp F inj) c
    funext x
    have t := hc (fun i => Real.exp (x.toAdd i)) (fun _ => Real.exp_pos _)
    simpa [eigenFn, Real.rpow_def_of_pos (Real.exp_pos _), Real.exp_sum,
      Finset.sum_apply, F, Function.comp_def] using t
