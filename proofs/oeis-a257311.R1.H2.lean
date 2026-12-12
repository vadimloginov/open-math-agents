import OMAReductions.R_oeis_a257311_R1
import Mathlib

-- Step oeis-a257311.R1.H2: hypothesis H2 of reduction oeis-a257311.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a257311


namespace OMA.AuxStep
open OMA.S_oeis_a257311

lemma valid (k : ℕ) :
    let l := terms k
    2 ≤ l.headD 0 ∧ Odd (l.headD 0) ∧ 4 ∈ l ∧ l.Nodup ∧ ∀ x ∈ l, 2 ≤ x := by
  induction k with
  | zero => norm_num [terms, List.headD, Odd]
            exact ⟨2, rfl⟩
  | succ k ih =>
    let l := terms k
    let q := l.headD 0
    obtain ⟨hq, ho, hf, hn, hb⟩ := ih
    change 2 ≤ q at hq
    have hc : (q - 2).Coprime q :=
      (Nat.coprime_self_sub_left hq).mpr (Nat.coprime_two_right.mpr ho).symm
    obtain ⟨p, hp, hprime, he⟩ :=
      Nat.forall_exists_prime_gt_and_modEq l.sum (by omega) hc
    have hd : q ∣ p + 2 := by
      apply Nat.modEq_zero_iff_dvd.mp
      have h := he.add_right 2
      rw [Nat.sub_add_cancel hq] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))
    have hg : Nat.gcd (p + 2) q = q :=
      Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hd (dvd_refl q))
    have hs : OMA.S_oeis_a257311.next l ∈
        {m : ℕ | 2 ≤ m ∧ (m - 2).Prime ∧ m ∉ l ∧ 1 < Nat.gcd m q} := by
      apply Nat.sInf_mem
      refine ⟨p + 2, by omega, by simpa using hprime, ?_, by omega⟩
      intro hm
      have := List.le_sum_of_mem hm
      omega
    let x := OMA.S_oeis_a257311.next l
    obtain ⟨hx, hpx, hnew, _⟩ := hs
    have hne : x ≠ 4 := fun e => hnew (e.symm ▸ hf : x ∈ l)
    change 2 ≤ x at hx
    have hodd : Odd x := by
      have h : Odd (x - 2) := hpx.odd_of_ne_two (show x - 2 ≠ 2 by omega)
      obtain ⟨t, ht⟩ := h
      exact ⟨t + 1, by omega⟩
    rw [terms]
    exact ⟨hx, hodd, List.mem_cons_of_mem _ hf, List.nodup_cons.mpr ⟨hnew, hn⟩,
      fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx) (hb y)⟩

lemma len (k : ℕ) : (terms k).reverse.length = k + 2 := by
  simp only [List.length_reverse]
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma entry (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    a n = (terms k).reverse[n - 1]'(by rw [len]; omega) := by
  rw [← List.getD_eq_getElem _ 0]
  induction k, hk using Nat.le_induction with
  | base => simp [a, Nat.ne_of_gt hn]
  | succ k hk ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [len]; omega)]
    exact ih

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a257311_R1.H2 := by
  open OMA.S_oeis_a257311 OMA.AuxStep in
    intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    change a i - 2 = a j - 2 at he
    let k := i + j
    rw [entry i k hi (by unfold k; omega), entry j k hj (by unfold k; omega)] at he
    obtain ⟨_, _, _, hn, hb⟩ := valid k
    have hr : (terms k).reverse.Nodup := by simpa using hn
    have bound (t : ℕ) (ht : t < (terms k).reverse.length) :
        2 ≤ (terms k).reverse[t] := hb _ (List.mem_reverse.mp (List.getElem_mem ht))
    have bi := bound (i - 1) (by rw [len]; unfold k; omega)
    have bj := bound (j - 1) (by rw [len]; unfold k; omega)
    have eq : i - 1 = j - 1 :=
      (hr.getElem_inj_iff (hi := by rw [len]; unfold k; omega)
        (hj := by rw [len]; unfold k; omega)).mp (by omega)
    omega
