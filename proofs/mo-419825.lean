import OMAStatements.S_mo_419825
import Mathlib

-- Problem: mo-419825
-- Upstream: https://mathoverflow.net/questions/419825
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_419825
open OMA.S_mo_419825 Finset

theorem binom_eq : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq n k, binom_eq n (k + 1), Nat.choose_succ_succ]

theorem altSign_eq (k : Nat) : altSign k = (-1) ^ k := by
  unfold altSign
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]

theorem foldl_aux (g : Nat → Int) : ∀ (n : Nat) (a : Int),
    (List.range n).foldl (fun acc j => acc + g j) a = a + ∑ j ∈ range n, g j
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_aux g n a]
    simp [Finset.sum_range_succ, add_assoc]

theorem foldl_eq (g : Nat → Int) (n : Nat) :
    (List.range n).foldl (fun acc j => acc + g j) 0 = ∑ j ∈ range n, g j := by
  rw [foldl_aux]; simp

theorem I1 (c y : Nat) (hc : 1 ≤ c) :
    ∑ k ∈ range (c + 1), (-1 : Int) ^ k * (c.choose k : Int) * ((y + k).choose (c - 1) : Int) = 0 := by
  have h := fwdDiff_iter_eq_sum_shift (h := 1) (fun x : Nat => ((x.choose (c - 1) : Nat) : Int)) c y
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hz : fwdDiff 1 ((fwdDiff 1)^[c'] (fun x : Nat => ((x.choose (c' + 1 - 1) : Nat) : Int))) y = 0 := by
    have e := fwdDiff_iter_choose 0 c'
    simp only [add_zero] at e
    simp only [Nat.add_sub_cancel]
    rw [e]
    simp
  rw [Function.iterate_succ_apply', hz] at h
  have key : ∑ k ∈ range (c' + 1 + 1), (-1 : Int) ^ k * ((c' + 1).choose k : Int) *
      ((y + k).choose (c' + 1 - 1) : Int) =
      (-1) ^ (c' + 1) * ∑ k ∈ range (c' + 1 + 1),
        ((-1 : Int) ^ (c' + 1 - k) * ((c' + 1).choose k : Int)) •
          (((y + k • 1).choose (c' + 1 - 1) : Nat) : Int) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    simp only [smul_eq_mul, smul_eq_mul, mul_one]
    have : (-1 : Int) ^ (c' + 1) * (-1) ^ (c' + 1 - k) = (-1) ^ k := by
      rw [← pow_add, show c' + 1 + (c' + 1 - k) = k + 2 * (c' + 1 - k) by omega, pow_add, pow_mul]
      simp
    rw [← mul_assoc, ← mul_assoc, this]
  rw [key, ← h, mul_zero]

theorem rel_b (n d : Nat) (hd : d + 2 ≤ n) (m : Nat) (hm : m ≤ d) :
    ∑ j ∈ range (n - d + 1), altSign j * (binom (n - d) j : Int) * blowupIntNum n d (m + j) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · obtain ⟨c', hc'⟩ : ∃ c', n - d = c' + 1 + 1 := ⟨n - d - 2, by omega⟩
    rw [hc', Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ j ∈ range (c' + 1), altSign (j + 1) * (binom (c' + 1 + 1) (j + 1) : Int) *
        blowupIntNum n d (0 + (j + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_range] at hj
      unfold blowupIntNum
      rw [if_neg (by omega), if_pos (by omega)]
      ring
    rw [hmid]
    unfold blowupIntNum
    rw [if_pos rfl, if_neg (by omega), if_neg (by omega), binom_eq, binom_eq, binom_eq,
      altSign_eq, altSign_eq, altSign_eq, hc']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one,
      zero_add, show c' + 1 + 1 - 1 = c' + 1 by omega, Nat.choose_self]
    rw [pow_succ]
    ring_nf
    rw [show (-1 : Int) ^ (c' * 2) = 1 by rw [pow_mul']; simp]
    ring
  · have hb : ∀ j, blowupIntNum n d (m + j) =
        altSign (n - d - 1) * ((m - 1 + j).choose (n - d - 1) : Int) := by
      intro j
      unfold blowupIntNum
      rw [if_neg (by omega)]
      split_ifs with h
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rw [binom_eq, show m + j - 1 = m - 1 + j by omega]
    simp_rw [hb]
    have h := I1 (n - d) (m - 1) (by omega)
    have : ∑ j ∈ range (n - d + 1), altSign j * (binom (n - d) j : Int) *
        (altSign (n - d - 1) * ((m - 1 + j).choose (n - d - 1) : Int)) =
        altSign (n - d - 1) * ∑ k ∈ range (n - d + 1),
          (-1 : Int) ^ k * ((n - d).choose k : Int) * ((m - 1 + k).choose (n - d - 1) : Int) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [altSign_eq k, binom_eq]
      ring
    rw [this, h, mul_zero]

end OMA.Aux_mo_419825

theorem OMA.solution : type_of% @OMA.S_mo_419825.main := by
  open OMA.S_mo_419825 OMA.Aux_mo_419825 Finset in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n d hd
    refine ⟨fun x y hx j k hj hk => by rw [hx j hj, hx k hk]; ring, fun x hx h r => ?_,
      fun x y j0 hj0 hb h1 k hk => ?_⟩
    · obtain ⟨rv, hrv⟩ := r
      by_cases hr : rv ≤ d
      · exact h ⟨rv, hrv⟩ hr
      · have := hx ⟨rv - d - 1, by omega⟩ (by simp only; omega)
        have e : (⟨d + 1 + (rv - d - 1), by omega⟩ : Fin (n + 1)) = ⟨rv, hrv⟩ :=
          Fin.ext (by simp only; omega)
        simp only at this
        rw [e] at this
        exact this
    · have := hb j0 k hj0 hk
      rw [h1, one_mul] at this
      rw [this, mul_comm]
  · intro n d hn hd
    have hrel : SatisfiesBlowupChowRelations n d (blowupIntNum n d) := by
      refine ⟨by simp [blowupIntNum], fun i h1 h2 => ?_, fun m hm => ?_⟩
      · unfold blowupIntNum; rw [if_neg (by omega), if_pos h2]
      · rw [foldl_eq]; exact rel_b n d hd m hm
    refine ⟨hrel, fun deg hdeg i hi => ?_⟩
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases h0 : i = 0
      · subst h0; rw [hdeg.1]; simp [blowupIntNum]
      by_cases h1 : i < n - d
      · rw [hdeg.2.1 i (by omega) h1]; unfold blowupIntNum; rw [if_neg h0, if_pos h1]
      have hm : i - (n - d) ≤ d := by omega
      have e1 := hdeg.2.2 _ hm
      have e2 := hrel.2.2 _ hm
      rw [foldl_eq, Finset.sum_range_succ] at e1 e2
      have hs : ∑ j ∈ range (n - d), altSign j * (binom (n - d) j : Int) * deg (i - (n - d) + j) =
          ∑ j ∈ range (n - d), altSign j * (binom (n - d) j : Int) *
            blowupIntNum n d (i - (n - d) + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [ih _ (by omega) (by omega)]
      rw [hs] at e1
      have e3 : altSign (n - d) * (binom (n - d) (n - d) : Int) * deg (i - (n - d) + (n - d)) =
          altSign (n - d) * (binom (n - d) (n - d) : Int) *
            blowupIntNum n d (i - (n - d) + (n - d)) := by linarith
      rw [show i - (n - d) + (n - d) = i by omega, binom_eq, Nat.choose_self, altSign_eq] at e3
      have hne : ((-1 : Int) ^ (n - d) * ((1 : Nat) : Int)) ≠ 0 := by simp
      exact mul_left_cancel₀ hne e3
  · intro n hn
    refine ⟨fun i h1 h2 => ?_, ?_⟩
    · unfold blowupIntNum; rw [if_neg (by omega), if_pos (by omega)]
    · unfold blowupIntNum
      rw [if_neg (by omega), if_neg (by omega), binom_eq, Nat.sub_zero, Nat.choose_self]
      simp
  · intro n d hn hd1 hd
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, ?_⟩
    · unfold blowupIntNum; rw [if_neg (by omega), if_pos h2]
    · unfold blowupIntNum
      rw [if_neg (by omega), if_neg (by omega), binom_eq, altSign_eq]
      apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    · unfold blowupIntNum
      rw [if_neg (by omega), if_neg (by omega), binom_eq, show n - d - 1 = n - d - 1 from rfl,
        show n - d - 1 = n - d - 1 from rfl, Nat.choose_self]
      simp
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · intro c sigma hc
    refine ⟨fun i h1 h2 => by simp [fultonBlowupInt, h2], fun h0 => ?_⟩
    simp only [fultonBlowupInt, lt_irrefl, if_false, Nat.sub_self]
    rw [altSign_eq]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
  · intro n d i hn hd h1 hi
    unfold fultonBlowupInt blowupIntNum linearNormalSegre
    rw [if_neg (by omega : i ≠ 0)]
    split_ifs with h
    · rfl
    · rw [binom_eq, binom_eq, altSign_eq, altSign_eq, altSign_eq,
        show n - d + (i - (n - d)) - 1 = i - 1 by omega,
        Nat.choose_symm_of_eq_add (show i - 1 = (i - (n - d)) + (n - d - 1) by omega),
        ← mul_assoc, ← pow_add,
        show i - 1 + (i - (n - d)) = (n - d - 1) + 2 * (i - (n - d)) by omega, pow_add, pow_mul]
      simp
  · intro c m hc hm
    rw [foldl_eq]
    have V := Ring.add_choose_eq (r := (c : Int)) (s := -(c : Int)) m (Commute.all _ _)
    rw [add_neg_cancel, Ring.choose_zero_pos Int (by omega),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at V
    rw [V]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    unfold linearNormalSegre
    simp only [binom_eq, altSign_eq]
    rw [Ring.choose_neg, Ring.choose_natCast]
    rw [show ((c : Int) + ((m - k : Nat) : Int) - 1) = ((c + (m - k) - 1 : Nat) : Int) by
        push_cast [show 1 ≤ c + (m - k) by omega]; ring,
      Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]
