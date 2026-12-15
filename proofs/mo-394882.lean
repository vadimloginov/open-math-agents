import OMAStatements.S_mo_394882
import Mathlib

-- Problem: mo-394882
-- Upstream: https://mathoverflow.net/questions/394882
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_394882
open OMA.S_mo_394882

lemma linear (u : ChQ) (D : PicQ) (hr : u.rk = 0) (hc : u.c1 = D) (x y : Int) :
    hilbBiPoly u x y = D.2 * x + D.1 * y + hrrChi u := by
  simp [hilbBiPoly, hrrChi, chMul, chLine, toddQ, picAdd, picScale, interQ, hr, hc]
  ring

lemma unique (u : ChQ) (D : PicQ)
    (f : ∀ x y, hilbBiPoly u x y = D.2 * x + D.1 * y + hrrChi u)
    (m n t : Int) (g : ∀ x y, hilbBiPoly u x y = m * x + n * y + t) :
    D = (n, m) ∧ hrrChi u = t := by
  have a := (f 0 0).symm.trans (g 0 0)
  have b := (f 1 0).symm.trans (g 1 0)
  have c := (f 0 1).symm.trans (g 0 1)
  simp at a b c
  exact ⟨Prod.ext (by simpa [a] using c) (by simpa [a] using b), a⟩

lemma cycle (cy : List (Nat × PicQ)) :
    (chCycle cy).rk = 0 ∧ (chCycle cy).c1 = cycleClass cy := by
  induction cy with
  | nil => exact ⟨rfl, rfl⟩
  | cons p tail ih =>
    obtain ⟨r, a, b⟩ := p
    simp [chCycle, cycleClass, chAdd, chScale, chIdealCurve, chSub, chLine,
      picSub, picAdd, picScale, ih.1, ih.2]

lemma effective (cy : List (Nat × PicQ))
    (h : ∀ p ∈ cy, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    0 ≤ (cycleClass cy).1 ∧ 0 ≤ (cycleClass cy).2 := by
  induction cy with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons p tail ih =>
    obtain ⟨r, D⟩ := p
    rw [List.forall_mem_cons] at h
    obtain ⟨ha, hb⟩ := ih h.2
    exact ⟨add_nonneg (mul_nonneg (Int.natCast_nonneg r) h.1.1) ha,
      add_nonneg (mul_nonneg (Int.natCast_nonneg r) h.1.2) hb⟩

end OMA.Aux_mo_394882

open OMA.S_mo_394882 OMA.Aux_mo_394882

theorem OMA.solution : type_of% @OMA.S_mo_394882.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y
    simp [hilbBiPoly, hrrChi, chIdealCurve, chSub, chLine, chMul, toddQ,
      picAdd, picScale, picSub, interQ]
    split_ands <;> ring
  · intro r c20 c21 c10 c11 u D
    have f := linear u D (sub_self r) rfl
    refine ⟨f, OMA.Aux_mo_394882.unique u D f, ?_, ?_⟩ <;> simp [f]
  · intro cy len u D
    obtain ⟨hr, hc⟩ := cycle cy
    have a : u.rk = 0 := by simp [u, chAdd, chZeroDim, hr]
    have b : u.c1 = D := by simp [u, D, chAdd, chZeroDim, picAdd, hc]
    have f := linear u D a b
    refine ⟨a, b, f, ?_⟩
    intro m n t g
    have e := (OMA.Aux_mo_394882.unique u D f m n t g).1
    refine ⟨e, fun h => ?_⟩
    have pos := effective cy h
    change 0 ≤ D.1 ∧ 0 ≤ D.2 at pos
    rw [e] at pos
    exact pos
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case' refine_8 =>
      intro D h
      exact Prod.ext (by simpa [interQ] using h (0, 1))
        (by simpa [interQ] using h (1, 0))
    all_goals
      intros
      simp [hilbBiPoly, hrrChi, chMul, chLine, toddQ, picAdd, picScale,
        picSub, canonicalQ, interQ]
      <;> split_ands <;> ring
