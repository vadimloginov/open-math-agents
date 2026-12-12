import OMAStatements.S_mo_337273
import Mathlib

-- Problem: mo-337273
-- Upstream: https://mathoverflow.net/questions/337273
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_337273 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_337273.main := by
  intro N hN
  have small : ∀ c : ℝ, Real.pi ^ 2 < c →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ torusDiamSq N ε < c := by
    intro c hc
    have ht : Tendsto (torusDiamSq N) (𝓝[>] (0 : ℝ)) (𝓝 (torusDiamSq N 0)) := by
      change ContinuousWithinAt (torusDiamSq N) (Set.Ioi 0) 0
      unfold torusDiamSq
      fun_prop
    have hlt : torusDiamSq N 0 < c := by simpa [torusDiamSq] using hc
    have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    exact (pos.and
      ((eventually_le_nhds (show (0 : ℝ) < 1 by norm_num) |>.filter_mono
        nhdsWithin_le_nhds).and (ht.eventually (gt_mem_nhds hlt)))).exists
  refine ⟨?_, small, ?_⟩
  · intro ε he he1
    let i : Fin N := ⟨0, hN⟩
    constructor
    · intro k hk
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
      change k j ≠ 0 at hj
      have hs : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
        have hp : (0 : ℤ) < k j ^ 2 := sq_pos_of_ne_zero hj
        exact_mod_cast (show (1 : ℤ) ≤ k j ^ 2 by omega)
      unfold torusEigenvalue
      by_cases h : j = i
      · subst j
        exact le_add_of_le_of_nonneg hs (by positivity)
      · have hb := Finset.single_le_sum (f := fun t => (k t : ℝ) ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)
        have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr he1
        exact le_add_of_nonneg_of_le (sq_nonneg _)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hi) (hs.trans hb))
    · refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
      · intro h
        simpa using congrFun h i
      · simp [torusEigenvalue, i]
  · intro c h
    by_contra! hc
    obtain ⟨ε, he, he1, hd⟩ := small c hc
    have hp : 0 < torusDiamSq N ε := by unfold torusDiamSq; positivity
    exact hd.not_ge ((div_le_one hp).mp (h ε he he1))
