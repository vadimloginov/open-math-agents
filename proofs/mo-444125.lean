import OMAStatements.S_mo_444125
import Mathlib

-- Problem: mo-444125
-- Upstream: https://mathoverflow.net/questions/444125
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_444125.main := by
  constructor
  · intro M K _ _ _ _ P π γ ℓ hP hπ hγc hγ
    let displacement (r : ℝ) (k : K) := dist (π k) (P (γ k (ℓ + r)))
    have bounded (r : ℝ) : BddAbove (Set.range (displacement r)) :=
      (isCompact_range (hπ.dist (hP.continuous.comp (hγc (ℓ + r))))).bddAbove
    change LipschitzWith 1 (fun r : ℝ => sSup (Set.range (displacement r)))
    apply LipschitzWith.of_le_add
    intro r s
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    have hcurve : dist (P (γ k (ℓ + s))) (P (γ k (ℓ + r))) ≤ dist r s := by
      have h := (hP.comp (hγ k)).dist_le_mul (ℓ + s) (ℓ + r)
      simpa only [Function.comp_apply, NNReal.coe_one, one_mul, Real.dist_eq,
        add_sub_add_left_eq_sub, abs_sub_comm s r] using h
    calc
      displacement r k ≤ displacement s k +
          dist (P (γ k (ℓ + s))) (P (γ k (ℓ + r))) := dist_triangle _ _ _
      _ ≤ sSup (Set.range (displacement s)) + dist r s :=
        add_le_add (le_csSup (bounded s) (Set.mem_range_self k)) hcurve
  · intro Q hzero hclosed hextend t ht
    let S : Set ℝ := {x | 0 ≤ x ∧ Q x}
    have hsubset : Set.Icc 0 t ⊆ S := by
      apply IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
        (hclosed.inter isClosed_Icc) (show (0 : ℝ) ∈ S from ⟨le_rfl, hzero⟩)
      intro l hl hinitial
      obtain ⟨ε, hε, hnext⟩ := hextend l hl.1
        (fun x hx hxl => (hinitial ⟨hx, hxl⟩).2)
      apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
      refine ⟨l + ε, lt_add_of_pos_right _ hε, ?_⟩
      intro x hx
      have hx0 : 0 ≤ x := hl.1.trans hx.1.le
      exact ⟨hx0, hnext x hx0 hx.2.le⟩
    exact (hsubset ⟨ht, le_rfl⟩).2
