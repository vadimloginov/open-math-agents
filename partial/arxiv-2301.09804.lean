import OMAStatements.S_arxiv_2301_09804
import Mathlib

-- ID: arxiv-2301.09804
-- UTC: 2026-12-26T10:21:16Z
-- SHA: d9f1eba1d76f9d52a08073ca1aaf29de0fbde64a
-- Model: GPT-6
-- Remaining: prove the count estimates, especially the upper product
-- bound with log B at most C_p times delta, uniformly in the representation.

open OMA.S_arxiv_2301_09804 Filter Real
open scoped Topology

theorem OMA.partial_1 {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (p : ℕ) (B C : ℝ) (hb : 1 ≤ B)
    (hp : ∀ n, 1 ≤ (d ρ p n : ℝ))
    (hm : ∀ m n, (d ρ p (m+n) : ℝ) ≤ B * d ρ p m * d ρ p n)
    (hu : ∀ n : ℕ, (d ρ p n : ℝ) ≤ delta ρ p ^ n)
    (hl : log B ≤ C * delta ρ p) :
    0 < cconst ρ p ∧ log ((cconst ρ p)⁻¹) ≤ C * delta ρ p := by
  have b : 0 < B := by linarith
  have h (n) : 0 < (d ρ p n : ℝ) := lt_of_lt_of_le zero_lt_one (hp n)
  let u := fun n => log B + log (d ρ p n : ℝ)
  have s : Subadditive u := by
    intro m n
    have e := Real.log_le_log (h _) (hm m n)
    rw [log_mul (mul_pos b (h m)).ne' (h n).ne', log_mul b.ne' (h m).ne'] at e
    unfold u
    linarith
  have bd : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (add_nonneg (log_nonneg hb) (log_nonneg (hp n))) (Nat.cast_nonneg n)
  have z : Tendsto (fun n : ℕ => log B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have eq : delta ρ p = exp s.lim := by
    apply Tendsto.limUnder_eq
    have l := ((s.tendsto_lim bd).sub z).rexp
    rw [sub_zero] at l
    apply l.congr'
    filter_upwards with n
    rw [Real.rpow_def_of_pos (h n)]
    unfold u
    congr 1
    ring
  have pos : 0 < delta ρ p := eq.symm ▸ exp_pos _
  have low : B⁻¹ ≤ cconst ρ p := by
    unfold cconst
    apply le_liminf_of_le
    · have bounded : IsBoundedUnder (· ≤ ·) atTop
          (fun n : ℕ => (d ρ p n : ℝ) / delta ρ p ^ n) :=
        ⟨1, show ∀ᶠ n : ℕ in atTop, (d ρ p n : ℝ) / delta ρ p ^ n ≤ 1 from Eventually.of_forall fun n => (div_le_one (pow_pos pos n)).2 (hu n)⟩
      exact bounded.isCoboundedUnder_ge
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have e := (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp (s.lim_le_div bd hn.ne')
    unfold u at e
    have a := exp_le_exp.mpr e
    rw [mul_comm, exp_nat_mul, ← eq, exp_add, exp_log b, exp_log (h n)] at a
    rw [inv_eq_one_div, div_le_div_iff₀ b (pow_pos pos n), one_mul, mul_comm _ B]
    exact a
  have cp := lt_of_lt_of_le (inv_pos.mpr b) low
  exact ⟨cp, (Real.log_le_log (inv_pos.mpr cp)
    (by simpa using one_div_le_one_div_of_le (inv_pos.mpr b) low : (cconst ρ p)⁻¹ ≤ B)).trans hl⟩

#print axioms OMA.partial_1
