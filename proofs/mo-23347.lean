import OMAStatements.S_mo_23347
import Mathlib

-- Problem: mo-23347
-- Upstream: https://mathoverflow.net/questions/23347
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_23347 in
theorem OMA.solution : type_of% @OMA.S_mo_23347.main := by
  intro X T x y hx hy
  have fam_nsmul : ∀ (v : FreeAbelianGroup X), Family v → ∀ n : ℕ, Family (n • v) := by
    intro v hv n
    induction n with
    | zero => simpa using (Family.empty : Family (0 : FreeAbelianGroup X))
    | succ k ih => rw [succ_nsmul]; exact Family.sum ih hv
  have step_rel : ∀ a b : FreeAbelianGroup X, Step T a b → a - b ∈ relations T := by
    intro a b h
    induction h with
    | keep _ => simp
    | split h => exact AddSubgroup.subset_closure ⟨_, _, _, h, rfl⟩
    | sum _ _ ih1 ih2 =>
      have e : ∀ p q r s : FreeAbelianGroup X, (p + r) - (q + s) = (p - q) + (r - s) := by
        intros; abel
      rw [e]; exact AddSubgroup.add_mem _ ih1 ih2
  have inv : ∀ v ∈ relations T, ∃ s w, Family s ∧ Family (s + v) ∧ Step T (s + v) w ∧ Step T s w := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨a, b, c, h, rfl⟩ := hv
      refine ⟨FreeAbelianGroup.of a + FreeAbelianGroup.of c, FreeAbelianGroup.of a + FreeAbelianGroup.of c, ?_, ?_, ?_, ?_⟩
      · exact Family.sum (Family.single a) (Family.single c)
      · rw [add_sub_cancel]; exact Family.single b
      · rw [add_sub_cancel]; exact Step.split h
      · exact Step.keep (Family.sum (Family.single a) (Family.single c))
    | zero =>
      refine ⟨0, 0, Family.empty, ?_, ?_, Step.keep Family.empty⟩
      · rw [add_zero]; exact Family.empty
      · rw [add_zero]; exact Step.keep Family.empty
    | add v1 v2 _ _ ih1 ih2 =>
      obtain ⟨s1, w1, f1, g1, h1, k1⟩ := ih1
      obtain ⟨s2, w2, f2, g2, h2, k2⟩ := ih2
      have e : s1 + s2 + (v1 + v2) = (s1 + v1) + (s2 + v2) := by abel
      refine ⟨s1 + s2, w1 + w2, Family.sum f1 f2, ?_, ?_, Step.sum k1 k2⟩
      · rw [e]; exact Family.sum g1 g2
      · rw [e]; exact Step.sum h1 h2
    | neg v _ ih =>
      obtain ⟨s, w, f, g, h, k⟩ := ih
      have e : s + v + -v = s := by abel
      exact ⟨s + v, w, g, by rw [e]; exact f, by rw [e]; exact k, h⟩
  constructor
  · rintro ⟨n, hn, h⟩
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨s, w, f, g, h1, k⟩ := inv _ h
    refine ⟨n, hn, s, w + n • y, f, ?_, ?_⟩
    · have e : n • x + s = (s + n • (x - y)) + n • y := by rw [nsmul_sub]; abel
      rw [e]; exact Step.sum h1 (Step.keep (fam_nsmul y hy n))
    · rw [add_comm]; exact Step.sum k (Step.keep (fam_nsmul y hy n))
  · rintro ⟨n, hn, u, z, _, h1, h2⟩
    refine ⟨n, hn, ?_⟩
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have e : n • (x - y) = (n • x + u - z) - (n • y + u - z) := by rw [nsmul_sub]; abel
    rw [e]; exact AddSubgroup.sub_mem _ (step_rel _ _ h1) (step_rel _ _ h2)
