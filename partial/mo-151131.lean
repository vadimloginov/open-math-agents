import OMAStatements.S_mo_151131
-- ID: mo-151131
-- UTC: 2026-12-26T19:04:00Z
-- SHA: 78d8b55a7c89067272942d122925ba68dd431b92
-- Model: GPT-6

/- For k = 2500 n + 2250, matching the suffix of 9^k against d^k followed
by 0001 determines n modulo 10^m from m+5 places. This does not exclude
the surviving residue class or settle unique decoding for all even k. -/

open Nat

theorem OMA.partial_1 (x s u : ℕ) (hs : 2 ≤ s) (hx : 1 ≤ x)
    (h : x ≡ 1 + 10^s * u [MOD 10^(s+1)]) (m t : ℕ) :
    x^(10^m*t) ≡ 1 + 10^(s+m)*(u*t) [MOD 10^(s+m+1)] := by
  have lin (y a : ℕ) (ha : 2 ≤ a) (hy : 1 ≤ y)
      (e : y ≡ 1 + 10^a * u [MOD 10^(a+1)]) (b : ℕ) :
      ∃ v, v ≡ u [MOD 10] ∧
        y^b ≡ 1 + 10^a*(v*b) [MOD 10^(a+2)] := by
    have he : 1 ≡ y [MOD 10^a] := by
      exact (Nat.left_modEq_add_iff.mpr (dvd_mul_right (10^a) u) : 1 ≡ 1 + 10^a*u [MOD 10^a]).trans (e.symm.of_dvd (pow_dvd_pow _ (by omega)))
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_exists_eq_add hy).mp he
    rw [hv, pow_succ] at e
    refine ⟨v, Nat.ModEq.mul_left_cancel' (by positivity : 10^a ≠ 0)
      (Nat.ModEq.add_left_cancel' 1 e), ?_⟩
    rw [hv]
    induction b with
    | zero => simp [Nat.ModEq]
    | succ b ih =>
      rw [pow_succ]
      apply (ih.mul_right _).trans
      rw [show (1 + 10^a*(v*b))*(1+10^a*v) =
        1 + 10^a*(v*(b+1)) + 10^(a+a)*(v*v*b) by rw [pow_add]; ring]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have step (i : ℕ) : x^(10^i) ≡ 1 + 10^(s+i)*u [MOD 10^(s+i+1)] := by
    induction i with
    | zero => simpa
    | succ i ih =>
      obtain ⟨v,hv,hb⟩ := lin _ _ (by omega) (one_le_pow₀ hx) ih 10
      rw [pow_succ 10 i, pow_mul, ← Nat.add_assoc s i 1]
      rw [show 10^(s+i)*(v*10) = 10^(s+i+1)*v by rw [pow_succ]; ring] at hb
      exact hb.trans ((by rw [pow_succ 10 (s+i+1)]; exact hv.mul_left' (10^(s+i+1)) :
        10^(s+i+1)*v ≡ 10^(s+i+1)*u [MOD 10^(s+i+1+1)]).add_left 1)
  obtain ⟨v,hv,hb⟩ := lin _ _ (by omega) (one_le_pow₀ hx) (step m) t
  rw [pow_mul]
  apply (hb.of_dvd (pow_dvd_pow _ (by omega : s+m+1 ≤ s+m+2))).trans
  rw [pow_succ]
  exact ((hv.mul_right t).mul_left' _).add_left 1

set_option maxHeartbeats 800000 in
theorem OMA.partial_2 (d m n r : ℕ) (hd : d = 3 ∨ d = 7) (hn : n ≤ r)
    (h : ∀ i ∈ ({n,r} : Set ℕ),
      9^(2500*i+2250) ≡ 1 + 10000*d^(2500*i+2250) [MOD 10^(5+m)]) :
    n ≡ r [MOD 10^m] := by
  have ed : d^2500 ≡ 1 + 10^2*0 [MOD 10^(2+1)] := by
    rcases hd with rfl|rfl <;> decide +kernel
  have e9 : 9^2500 ≡ 1 + 10^5*1 [MOD 10^(5+1)] := by decide +kernel
  induction m with
  | zero => exact Nat.modEq_one
  | succ m ih =>
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hn).mp
      (ih fun i hi => (h i hi).of_dvd (pow_dvd_pow _ (by omega)))
    have eq (b : ℕ) : b^(2500*r+2250) =
        b^(2500*n+2250)*(b^2500)^(10^m*t) := by
      rw [ht, ← pow_mul, ← pow_add]
      exact congrArg (fun z : ℕ => b^z) (by ring)
    have e := OMA.partial_1 _ _ _ (by decide) (one_le_pow₀ (by omega : 1 ≤ d)) ed m t
    rw [zero_mul, mul_zero, add_zero] at e
    have de := e.mul_left (d^(2500*n+2250))
    rw [mul_one, ← eq] at de
    have de' : 10000*d^(2500*r+2250) ≡ 10000*d^(2500*n+2250) [MOD 10^(5+(m+1))] := by
      rw [show 5+(m+1) = 4+(2+m) by omega, pow_add]
      exact (de.of_dvd (pow_dvd_pow _ (by omega : 2+m ≤ 2+m+1))).mul_left' 10000
    have E := (h r (by simp)).trans ((de'.add_left 1).trans (h n (by simp)).symm)
    rw [eq 9] at E
    have E' : (9^2500)^(10^m*t) ≡ 1 [MOD 10^(5+m+1)] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (((by decide : Nat.Coprime 10 9).pow_left (5+m+1)).pow_right (2500*n+2250))
      rw [mul_one]
      exact E
    have f := (OMA.partial_1 _ _ _ (by decide) (one_le_pow₀ (by decide)) e9 m t).symm.trans E'
    rw [one_mul, pow_succ 10 (5+m), Nat.add_modEq_left_iff] at f
    obtain ⟨u,hu⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 10^(5+m)) f
    exact (Nat.modEq_iff_exists_eq_add hn).mpr ⟨u, by rw [ht,hu,pow_succ,mul_assoc]⟩

