import OMAStatements.S_mo_181388
import Mathlib

-- Problem: mo-181388
-- Upstream: https://mathoverflow.net/questions/181388
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_181388.main := by
  constructor
  · intro Q a r h ha har hr
    have hrp := ha.trans_le har
    have hm : r ∈ Ioc (0 : ℝ) 1 := ⟨hrp, hr⟩
    have hl := h hm ⟨zero_lt_one, le_rfl⟩ hr
    have hu := h ⟨ha, har.trans hr⟩ hm har
    constructor
    · field_simp
      nlinarith
    · field_simp
      nlinarith
  intro a r x ha hab hr hrb
  let d := 1 - 2 * a * (1 - r ^ 2)
  have hd : 0 < d := by
    unfold d
    nlinarith [mul_pos ha (sq_pos_of_pos hr)]
  constructor
  · let s := Real.sqrt (1 - r ^ 2)
    have hs : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    let t := 2 * a * r * x * s / d
    let c := a * r ^ 2 * x ^ 2 / d
    have he (y : ℝ) :
        Real.exp (a * (r * x + s * y) ^ 2) * Real.exp (-(y ^ 2) / 2) =
        Real.exp (-(d / 2) * (y - t) ^ 2) * Real.exp c := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold t c
      field_simp
      unfold d
      ring_nf
      rw [hs]
      ring
    rw [funext he]
    rw [integral_mul_const, integral_sub_right_eq_self
      (fun z : ℝ => Real.exp (-(d / 2) * z ^ 2)) t, integral_gaussian]
    rw [show Real.pi / (d / 2) = 2 * Real.pi / d by rw [div_div_eq_mul_div, mul_comm],
      Real.sqrt_div (by positivity), ← mul_assoc]
    change _ * Real.exp c = (1 / Real.sqrt d) * Real.exp c
    field_simp
  · intro q
    change q * (a * r ^ 2 / d) < 1 / 2 ↔ _
    field_simp
    unfold d
    constructor <;> intro h <;> linarith
