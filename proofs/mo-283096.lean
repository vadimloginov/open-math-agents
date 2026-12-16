import OMAStatements.S_mo_283096
import Mathlib

-- Problem: mo-283096
-- Upstream: https://mathoverflow.net/questions/283096
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_283096
open OMA.S_mo_283096 Finset Real

lemma count {q a b : ℝ} (hq : 1 < q) (ha : 1 ≤ a) (hab : a ≤ b) :
    (gapIntegers q a b).Finite ∧
    ((gapIntegers q a b).ncard : ℝ) ≤
      (b-a) * (1 / (1-q⁻¹)) + (log b / log q + 1) := by
  have qp : 0 < q := by linarith
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have lq := log_pos hq
  let K := ⌈log b / log q⌉₊
  let F := fun k : ℕ => ({k} : Finset ℕ) ×ˢ Ioc ⌊a / q^k⌋₊ ⌊b / q^k⌋₊
  let T := (Ico 0 K).biUnion F
  have sub : gapIntegers q a b ⊆ (T : Set (ℕ × ℕ)) := by
    rintro ⟨k,m⟩ ⟨ho,hl,hu⟩
    change a < q^k * (m : ℝ) at hl
    change q^k * (m : ℝ) < b at hu
    have hm : 1 ≤ (m : ℝ) := by
      change Odd m at ho
      obtain ⟨j, rfl⟩ := ho
      simp
    have pk := pow_pos qp k
    have hk : k < K := by
      apply Nat.lt_ceil.mpr
      rw [lt_div_iff₀ lq, ← log_pow]
      exact log_lt_log pk (lt_of_le_of_lt (le_mul_of_one_le_right pk.le hm) hu)
    refine mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨Nat.zero_le _, hk⟩, ?_⟩
    refine mem_product.mpr ⟨mem_singleton_self _, mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.floor_lt (by positivity : 0 ≤ a / q^k) |>.mpr
        ((div_lt_iff₀ pk).mpr (by rwa [mul_comm]))
    · exact Nat.le_floor ((le_div_iff₀ pk).mpr (by rw [mul_comm]; exact hu.le))
  refine ⟨T.finite_toSet.subset sub, ?_⟩
  have ht := Set.ncard_le_ncard sub T.finite_toSet
  rw [Set.ncard_coe_finset] at ht
  calc
    _ ≤ ((∑ k ∈ Ico 0 K, (F k).card : ℕ) : ℝ) := by
      exact_mod_cast ht.trans card_biUnion_le
    _ ≤ ∑ k ∈ Ico 0 K, ((b-a) * (q⁻¹)^k + 1) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro k _
      have h := Nat.floor_mono (div_le_div_of_nonneg_right hab (pow_pos qp k).le)
      simp only [F, card_product, card_singleton, one_mul, Nat.card_Ioc, Nat.cast_sub h]
      rw [inv_pow, ← div_eq_mul_inv, sub_div]
      linarith [Nat.floor_le (by positivity : 0 ≤ b / q^k), Nat.lt_floor_add_one (a / q^k)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
        simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := K)
          (inv_nonneg.mpr qp.le) (inv_lt_one_of_one_lt₀ hq)
      · simpa [K] using (Nat.ceil_lt_add_one
          (div_nonneg (log_nonneg (ha.trans hab)) lq.le)).le

end OMA.Aux_mo_283096

open OMA.S_mo_283096 OMA.Aux_mo_283096 Real

theorem OMA.solution : type_of% @OMA.S_mo_283096.main := by
  rintro q hq _ ⟨C,hC,N,hN⟩
  have lq := log_pos hq
  have hi := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  refine ⟨C * (1 / (1-q⁻¹)) + ((1+C) / log q + 1), by positivity,
    max N ⌈exp 1⌉₊, ?_⟩
  intro n hn
  let a := tailPrime n
  let b := tailPrime (n+1)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hab : a ≤ b := by
    unfold b a tailPrime
    exact_mod_cast mono.monotone (Nat.le_succ (n+1))
  have he : exp 1 ≤ a := by
    apply (Nat.le_ceil (exp 1)).trans
    unfold a tailPrime
    exact_mod_cast ((le_max_right _ _).trans hn).trans ((Nat.le_succ n).trans mono.le_apply)
  have ha : 1 ≤ a := (one_le_exp_iff.mpr zero_le_one).trans he
  have ap : 0 < a := by linarith
  have bp : 0 < b := ap.trans_le hab
  have hl : 1 ≤ log a := by simpa using log_le_log (exp_pos _) he
  have hs : log a ≤ log a ^ 2 := by nlinarith
  have hg : b-a ≤ C * log a ^ 2 := hN n ((le_max_left _ _).trans hn)
  have hb : log b ≤ (1+C) * log a ^ 2 := by
    have h := log_le_sub_one_of_pos (div_pos bp ap)
    rw [log_div bp.ne' ap.ne'] at h
    have hd : b / a ≤ b-a+1 := by
      rw [div_le_iff₀ ap]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha)]
    linarith
  obtain ⟨hf, hc⟩ := OMA.Aux_mo_283096.count hq ha hab
  refine ⟨hf, hc.trans ?_⟩
  calc
    _ ≤ C * log a ^ 2 * (1 / (1-q⁻¹)) + ((1+C) * log a ^ 2 / log q + log a ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
        (add_le_add (div_le_div_of_nonneg_right hb lq.le) (hl.trans hs))
    _ = _ := by unfold a; ring
