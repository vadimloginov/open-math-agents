import OMAStatements.S_mo_177149
import Mathlib

-- Problem: mo-177149
-- Upstream: https://mathoverflow.net/questions/177149
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  intro E _ _
  have bound (P : E →L[ℝ] E) (hp : P.comp P = P) (hn : P ≠ 0) : (1 : ℝ) ≤ ‖P‖ := by
    have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hn
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_one]
    simpa only [hp] using P.opNorm_comp_le P
  refine ⟨bound, ?_, ?_⟩
  · intro P hp Q
    have hq : Q.comp Q = Q := by
      ext x
      have hx : P (P x) = P x := DFunLike.congr_fun hp x
      simp [Q, hx]
    exact ⟨hq, fun hn => bound Q hq (sub_ne_zero.mpr (Ne.symm hn))⟩
  · intro P B hp hn hb
    obtain ⟨m, hm⟩ := hn
    exact (bound (P m) (hp m) hm).trans (hb m)
