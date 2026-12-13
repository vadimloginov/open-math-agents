import OMAStatements.S_mo_263198
import Mathlib

-- Problem: mo-263198
-- Upstream: https://mathoverflow.net/questions/263198
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263198.main) := by
  intro h
  let A : NNReal → ENNReal := fun x => if x ≤ 1 then 0 else ⊤
  have hm : Monotone A := by
    intro x y hxy
    by_cases hy : y ≤ 1
    · simp [A, hy, hxy.trans hy]
    · simp [A, hy]
  have hc : ∀ x, Filter.Tendsto A (nhdsWithin x (Set.Iio x)) (nhds (A x)) := by
    intro x
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    by_cases hx : x ≤ 1
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hyx : y < x := hy
      simp [A, hx, hyx.le.trans hx]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hx))] with y hy
      have hy' : 1 < y := hy
      simp [A, hx, hy'.not_ge]
  obtain ⟨c, _, hf, hi⟩ := h A hm hc ⟨1, zero_lt_one, by simp [A]⟩
  have hlt : ((1 : NNReal) : ENNReal) < c := by
    by_contra! hle
    simpa [A] using hi 1 hle
  obtain ⟨y, hy, hyc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hy' : 1 < y := ENNReal.coe_lt_coe.mp hy
  simpa [A, hy'.not_ge] using hf y hyc
