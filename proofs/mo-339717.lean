import OMAStatements.S_mo_339717
import Mathlib

-- Problem: mo-339717
-- Upstream: https://mathoverflow.net/questions/339717
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Finset


theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  intro S _ Q _ forget hc n D p q ⟨x, hxp, hxq⟩
  have hne : (OMA.S_mo_339717.stratum forget n D q).Nonempty :=
    closure_nonempty_iff.mp ⟨x, hxq⟩
  obtain ⟨y, hy1, hyd, -, -⟩ := hne
  obtain ⟨hx1, hpdec, hxle, -⟩ := hxp
  have hs : ∀ k, OMA.S_mo_339717.height p (k+1) = OMA.S_mo_339717.height p k + p k := by
    intro k; simp [OMA.S_mo_339717.height, Finset.sum_range_succ]
  have hsq : ∀ k, OMA.S_mo_339717.height q (k+1) = OMA.S_mo_339717.height q k + q k := by
    intro k; simp [OMA.S_mo_339717.height, Finset.sum_range_succ]
  have h0 : ∀ r : ℕ → ℚ, OMA.S_mo_339717.height r 0 = 0 := by
    intro r; simp [OMA.S_mo_339717.height]
  have heq : OMA.S_mo_339717.height p n = OMA.S_mo_339717.height q n := by rw [hx1, hy1]
  have V : ∀ i, i+1 < n → q (i+1) < q i →
      OMA.S_mo_339717.height q (i+1) ≤ OMA.S_mo_339717.height p (i+1) := by
    intro i hi hlt
    have hcl : IsClosed (Set.range (forget (i+1) (OMA.S_mo_339717.height q (i+1)))) :=
      (hc _ _).isClosed_range
    have hsub : OMA.S_mo_339717.stratum forget n D q ⊆
        Set.range (forget (i+1) (OMA.S_mo_339717.height q (i+1))) :=
      fun z hz => hz.2.2.2 i hi hlt
    exact hxle (i+1) hi.le _ (closure_minimal hsub hcl hxq)
  have L : ∀ k, k < n → q k ≤ p k →
      OMA.S_mo_339717.height q k ≤ OMA.S_mo_339717.height p k := by
    intro k
    induction k with
    | zero => intro _ _; rw [h0, h0]
    | succ k ih =>
      intro hk hpq
      have a := hs k
      have b := hsq k
      by_cases hv : q (k+1) < q k
      · exact V k hk hv
      · have e : q (k+1) = q k := le_antisymm (hyd k hk) (not_lt.mp hv)
        have := ih (by omega) (by linarith [hpdec k hk])
        linarith [hpdec k hk]
  have R : ∀ m k, k + m + 1 = n → p k < q k →
      OMA.S_mo_339717.height q k ≤ OMA.S_mo_339717.height p k := by
    intro m
    induction m with
    | zero =>
      intro k hk hpq
      have a := hs k
      have b := hsq k
      rw [show k + 1 = n by omega] at a b
      linarith
    | succ m ih =>
      intro k hk hpq
      have a := hs k
      have b := hsq k
      by_cases hv : q (k+1) < q k
      · have := V k (by omega) hv
        linarith
      · have e : q (k+1) = q k := le_antisymm (hyd k (by omega)) (not_lt.mp hv)
        have := ih (k+1) (by omega) (by linarith [hpdec k (by omega)])
        linarith
  have F : ∀ k, k ≤ n → OMA.S_mo_339717.height q k ≤ OMA.S_mo_339717.height p k := by
    intro k hk
    rcases eq_or_lt_of_le hk with h | h
    · subst h
      exact heq.ge
    · by_cases hpq : q k ≤ p k
      · exact L k h hpq
      · exact R (n - k - 1) k (by omega) (not_le.mp hpq)
  refine ⟨heq, fun k hk => ⟨F k hk, ?_⟩⟩
  have := F k hk
  linarith
