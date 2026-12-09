import OMAStatements.S_mo_294411
import Mathlib

-- Problem: mo-294411
-- Upstream: https://mathoverflow.net/questions/294411
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux294411
open MeasureTheory Module

theorem packing (N : ℕ) (b : Basis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (h : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → 2 ≤ ‖v‖) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≤
      volume (ZSpan.fundamentalDomain b) := by
  by_contra hlt
  rw [not_le] at hlt
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    (inferInstance : Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, y, hxy, hd⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain' b volume) measurableSet_ball.nullMeasurableSet hlt
  rw [Set.not_disjoint_iff] at hd
  obtain ⟨z, ⟨u, hu, hzu⟩, ⟨w, hw, hzw⟩⟩ := hd
  have h2 := h ((x - y : _) : EuclideanSpace ℝ (Fin N)) (x - y).2
    (fun h0 => hxy (sub_eq_zero.mp (Subtype.ext h0)))
  have hzu' : (x : EuclideanSpace ℝ (Fin N)) + u = z := hzu
  have hzw' : (y : EuclideanSpace ℝ (Fin N)) + w = z := hzw
  have e : ((x - y : _) : EuclideanSpace ℝ (Fin N)) = w - u := by
    rw [AddSubgroup.coe_sub, eq_sub_of_add_eq hzu', eq_sub_of_add_eq hzw']
    abel
  rw [e] at h2
  have hu' : ‖u‖ < 1 := by simpa using hu
  have hw' : ‖w‖ < 1 := by simpa using hw
  have := norm_sub_le w u
  linarith

end OMA.Aux294411

open MeasureTheory Module OMA.Aux294411 in
theorem OMA.solution : type_of% @OMA.S_mo_294411.main := by
  intro lam b h0 hvol hmin hrec
  have e0 : lam 24 = lam 0 / 2 ^ 0 := hrec 0
  have e1 : lam 48 = lam 24 / 2 ^ 24 := hrec 24
  have e2 : lam 72 = lam 48 / 2 ^ 48 := hrec 48
  have e3 : lam 96 = lam 72 / 2 ^ 72 := hrec 72
  have e4 : lam 120 = lam 96 / 2 ^ 96 := hrec 96
  have e5 : lam 144 = lam 120 / 2 ^ 120 := hrec 120
  have e6 : lam 168 = lam 144 / 2 ^ 144 := hrec 144
  have e7 : lam 192 = lam 168 / 2 ^ 168 := hrec 168
  have e8 : lam 216 = lam 192 / 2 ^ 192 := hrec 192
  have hl : lam 216 = 1 / 2 ^ 864 := by
    rw [e8, e7, e6, e5, e4, e3, e2, e1, e0, h0]
    simp only [div_div, ← pow_add, Nat.reduceAdd]
  have hv : lam 216 = (volume (ZSpan.fundamentalDomain (b 192))).toReal ^ 2 := hvol 192
  have hp := packing (192 + 24) (b 192) (hmin 192)
  have hb : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (192 + 24))) 1) =
      ENNReal.ofReal (Real.pi ^ 108 / (Nat.factorial 108 : ℝ)) := by
    have a1 : √Real.pi ^ (192 + 24) = Real.pi ^ 108 := by
      rw [show 192 + 24 = 2 * 108 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    have a2 : Real.Gamma (((192 + 24 : ℕ) : ℝ) / 2 + 1) = (Nat.factorial 108 : ℝ) := by
      rw [show (((192 + 24 : ℕ) : ℝ) / 2 + 1) = ((108 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
      a1, a2]
  by_cases htop : volume (ZSpan.fundamentalDomain (b 192)) = ⊤
  · rw [htop] at hv
    rw [hl] at hv
    norm_num at hv
  · have h3 := ENNReal.toReal_mono htop hp
    rw [hb, ENNReal.toReal_ofReal (by positivity)] at h3
    have hfac : ((Nat.factorial 108 : ℕ) : ℝ) < 3 ^ 108 * 2 ^ 432 := by
      exact_mod_cast (by decide +kernel : Nat.factorial 108 < 3 ^ 108 * 2 ^ 432)
    have hpi : (3 : ℝ) ^ 108 < Real.pi ^ 108 :=
      pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by norm_num)
    have h4 : (1 : ℝ) / 2 ^ 432 < Real.pi ^ 108 / (Nat.factorial 108 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      calc ((Nat.factorial 108 : ℕ) : ℝ) < 3 ^ 108 * 2 ^ 432 := hfac
        _ < Real.pi ^ 108 * 2 ^ 432 := mul_lt_mul_of_pos_right hpi (by positivity)
    have h5 : (1 : ℝ) / 2 ^ 432 < (volume (ZSpan.fundamentalDomain (b 192))).toReal :=
      lt_of_lt_of_le h4 h3
    have h6 := pow_lt_pow_left₀ h5 (by positivity) (two_ne_zero)
    have e : ((1 : ℝ) / 2 ^ 432) ^ 2 = 1 / 2 ^ 864 := by rw [div_pow, one_pow, ← pow_mul]
    rw [e, ← hv, hl] at h6
    exact lt_irrefl _ h6
