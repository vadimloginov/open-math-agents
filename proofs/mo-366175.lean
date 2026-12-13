import OMAStatements.S_mo_366175
import Mathlib

-- Problem: mo-366175
-- Upstream: https://mathoverflow.net/questions/366175
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set MeasureTheory

namespace OMA.Aux_mo_366175

lemma cut {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, (Icc 0 t).indicator f x) = ∫ x in (0 : ℝ)..t, f x := by
  have he : Ioc (0 : ℝ) 1 ∩ Icc 0 t = Ioc 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.1.le, h.2⟩⟩
  rw [setIntegral_indicator measurableSet_Icc, he, intervalIntegral.integral_of_le ht.1]

lemma prod (a b u v x : ℝ) :
    (Icc 0 u).indicator (fun _ => a) x * (Icc 0 v).indicator (fun _ => b) x =
    (Icc 0 (min u v)).indicator (fun _ => a * b) x := by
  simp only [indicator, mem_Icc, le_min_iff]
  split_ifs <;> simp <;> tauto

end OMA.Aux_mo_366175

open OMA.Aux_mo_366175

theorem OMA.solution : type_of% @OMA.S_mo_366175.main := by
  intro n t c ht
  constructor
  · intro h d h0 hc hd
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp only [Finset.sum_mul, ← indicator_mul_left]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hs : uIcc 0 (t i) ⊆ Icc (0 : ℝ) 1 := by
        rw [uIcc_of_le (ht i).1]
        exact Icc_subset_Icc le_rfl (ht i).2
      rw [cut (ht i), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hd x (hs hx)) (hc.mono hs).intervalIntegrable, h0, sub_zero]
    · intro i _
      exact ((continuousOn_const.mul hc).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).integrable.indicator measurableSet_Icc
  · rw [intervalIntegral.integral_of_le zero_le_one]
    simp only [sq, Finset.sum_mul]
    simp only [Finset.mul_sum, OMA.Aux_mo_366175.prod]
    have hi (i j : Fin n) : Integrable
        ((Icc 0 (min (t i) (t j))).indicator (fun _ => c i * c j))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (integrable_const _).indicator measurableSet_Icc
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : min (t i) (t j) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (ht i).1 (ht j).1, (min_le_left _ _).trans (ht i).2⟩
    rw [cut hm, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
