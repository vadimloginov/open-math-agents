import OMAStatements.S_mo_496276
import Mathlib

-- Problem: mo-496276
-- Upstream: https://mathoverflow.net/questions/496276
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_496276 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496276.main) := by
  intro H
  let h : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then 0 else 1)
  have hc : ∀ n, PowerSeries.coeff n h = if n = 0 then 0 else 1 := fun n => by
    simp [h]
  have comp : ∀ q : PowerSeries ℚ, (∀ n, PowerSeries.coeff n q = if n = 0 then (0:ℚ) else 1) →
      Computable (fun n : ℕ => Encodable.encode (PowerSeries.coeff n q)) := by
    intro q hq
    have : (fun n : ℕ => Encodable.encode (PowerSeries.coeff n q)) =
        fun n => if n = 0 then Encodable.encode (0:ℚ) else Encodable.encode (1:ℚ) := by
      funext n; rw [hq]; split_ifs <;> rfl
    rw [this]
    exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const _) (Primrec.const _)).to_comp
  have comp0 : Computable (fun n : ℕ => Encodable.encode (PowerSeries.coeff n (0 : PowerSeries ℚ))) := by
    simpa using (Computable.const (Encodable.encode (0:ℚ)) : Computable fun _ : ℕ => _)
  have nb : ¬ beyondUnit 2 h := by
    rintro ⟨r, hr, C, hC⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr
    have h1 := hC (n+1)
    rw [hc] at h1
    simp at h1
    have : r ^ n ≤ r ^ (n+1) := pow_le_pow_right₀ hr.le (by omega)
    linarith
  have b0 : ∀ r, boundedAt 2 0 r := fun r => ⟨0, fun n => by simp⟩
  have key := H 2 Nat.prime_two 2 (by norm_num) 1 one_pos
    (fun i => if i = 0 then Polynomial.X - Polynomial.X ^ 2 else 1)
    (by
      simp only [if_pos rfl]
      intro h0; have := congrArg (Polynomial.coeff · 1) h0; simp at this)
    h 0
    ⟨fun n => by rw [hc]; split_ifs <;> simp, comp h hc⟩
    ⟨fun n => by simp, comp0⟩
    (Or.inl nb) (Or.inr fun r _ _ => b0 r)
    (by
      simp only [solves, Fin.sum_univ_one]
      ext n
      rcases n with _ | n
      · simp [hc, sub_mul, pow_two, mul_assoc]
      · rcases n with _ | n
        · simp [hc, sub_mul, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_derivative]
        · simp [hc, sub_mul, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_derivative])
    (by simp [solves])
    (fun i => by fin_cases i; simpa using hc 0)
  exact nb (key.2 ⟨2, by norm_num, b0 2⟩)
