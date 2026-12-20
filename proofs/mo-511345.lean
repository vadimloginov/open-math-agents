import OMAStatements.S_mo_511345
import Mathlib

-- Problem: mo-511345
-- Upstream: https://mathoverflow.net/questions/511345
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_511345 Filter Topology Set
open scoped ContDiff

namespace OMA.Aux_mo_511345

lemma flat (k : ℕ) : u ∈ m ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    let n := k + 1
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos k
    let f : A := ⟨fun x => expNegInvGlue ((n : ℝ) * x),
      expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)⟩
    have hf : f ∈ m := by
      change expNegInvGlue ((n : ℝ) * 0) = 0
      simp
    have he : f ^ n = u := by
      apply Subtype.ext
      funext x
      rw [Subring.coe_pow, Pi.pow_apply]
      change expNegInvGlue ((n : ℝ) * x) ^ n = expNegInvGlue x
      rcases le_or_gt x 0 with hx | hx
      · rw [expNegInvGlue.zero_of_nonpos hx,
          expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn.le hx),
          zero_pow (Nat.succ_ne_zero k)]
      · simp only [expNegInvGlue, if_neg hx.not_ge, if_neg (mul_pos hn hx).not_ge,
          ← Real.exp_nat_mul]
        congr 1
        field_simp
    rw [← he]
    exact Ideal.pow_mem_pow hf n

lemma line (v : ℝ) (F : ℝ → ℝ) (h : ∀ t > 0, F (v * t) = 0) :
    v ∈ velocities F := by
  refine ⟨fun t => v * t, (contDiff_const.mul contDiff_id).contDiffAt, mul_zero v,
    ?_, ?_⟩
  · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul v
  · filter_upwards [self_mem_nhdsWithin] with t ht using h t ht

end OMA.Aux_mo_511345

open OMA.Aux_mo_511345

theorem OMA.solution : type_of% @OMA.S_mo_511345.main := by
  have hv : velocities u.val = Iic 0 := by
    ext v
    constructor
    · rintro ⟨γ, _, h0, hd, he⟩
      apply le_of_tendsto hd.tendsto_slope_zero_right
      filter_upwards [he, self_mem_nhdsWithin] with t ht hp
      change 0 < t at hp
      rw [zero_add, h0, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le
        (expNegInvGlue.zero_iff_nonpos.mp ht)
    · intro h
      exact line v _ fun _ ht => expNegInvGlue.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg h ht.le)
  have ha : velocities (fun _ => 0) = univ :=
    eq_univ_of_forall fun v => line v _ fun _ _ => rfl
  refine ⟨?_, expNegInvGlue.zero, ?_, hv, ha, ?_⟩
  · intro h
    change ∀ᶠ x in 𝓝 (0 : ℝ), expNegInvGlue x = 0 at h
    obtain ⟨x, hx, hp⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0)).exists
    exact (expNegInvGlue.pos_of_pos hp).ne' hx
  · intro k
    have hs : Ideal.span ({u} : Set A) ≤ m ^ k :=
      Ideal.span_le.mpr (singleton_subset_iff.mpr (flat k))
    rw [sup_assoc, sup_eq_right.mpr hs]
  · rw [hv, ha]
    intro h
    have : (1 : ℝ) ∈ Iic (0 : ℝ) := h.symm ▸ mem_univ _
    exact (one_pos : (0 : ℝ) < 1).not_ge this
