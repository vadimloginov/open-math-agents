import OMAReductions.R_mo_338528_R2
import Mathlib

-- Step mo-338528.R2.H1: hypothesis H1 of reduction mo-338528.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_338528 (u)


namespace OMA.AuxStep

open OMA.S_mo_338528 (u)

theorem prefix_bound' (n : ℕ) : ∃ b : ℕ, ∀ i < n, u i ≤ b := by
  induction n with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (u n), fun i hi => ?_⟩
    by_cases e : i = n
    · subst i
      exact le_max_right _ _
    · exact (hb i (by omega)).trans (le_max_left _ _)

theorem greedy' (n : ℕ) : IsLeast
    {m : ℕ | ∀ j < n, ∀ i < j,
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((m : ℤ) - u j) * ((j : ℤ) - i)}
    (u n) := by
  rw [OMA.S_mo_338528.u.eq_def n]
  refine ⟨Nat.sInf_mem ?_, fun m hm => Nat.sInf_le hm⟩
  obtain ⟨b, hb⟩ := prefix_bound' n
  refine ⟨b + b * n + 1, ?_⟩
  intro j hj i hi
  have hb' : (u j : ℤ) ≤ b := by exact_mod_cast hb j hj
  have hd : 0 ≤ (n : ℤ) - j := by omega
  have he : 1 ≤ (j : ℤ) - i := by omega
  have hz : 0 ≤ (b : ℤ) + (b : ℤ) * n + 1 - u j := by
    have := mul_nonneg (show (0 : ℤ) ≤ b by positivity) (show (0 : ℤ) ≤ n by positivity)
    linarith
  push_cast
  apply ne_of_lt
  calc
    ((u j : ℤ) - u i) * ((n : ℤ) - j) ≤ (b : ℤ) * ((n : ℤ) - j) :=
      mul_le_mul_of_nonneg_right (by omega) hd
    _ ≤ (b : ℤ) * n := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    _ < ((b : ℤ) + (b : ℤ) * n + 1 - u j) * 1 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left he hz

theorem not_three' {i j n v : ℕ} (hij : i < j) (hjn : j < n)
    (hi : u i = v) (hj : u j = v) (hn : u n = v) : False := by
  have h := (greedy' n).1 j hjn i hij
  exact h (by rw [hi, hj, hn, sub_self, zero_mul, zero_mul])

theorem pair_ncard' {v i j : ℕ} (hij : i < j) (hi : u i = v) (hj : u j = v) :
    Set.ncard {n : ℕ | u n = v} = 2 := by
  refine Set.ncard_eq_two.mpr ⟨i, j, hij.ne, ?_⟩
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    by_contra! h
    by_cases hni : n < i
    · exact not_three' hni hij hn hi hj
    · by_cases hnj : n < j
      · exact not_three' (by omega) hnj hi hn hj
      · exact not_three' hij (by omega) hi hj hn
  · rintro (rfl | rfl) <;> assumption

def L : List ℕ := [0,0,1,1,4,3,8,2,2,5,7,4,5,8,16,3,7,14,12,23,16,12,25,31,13,6,11,28,11,17,9,9,22,34,6]

def f (k : ℕ) : ℕ := L.getD k 0

def Adm (n m : ℕ) : Prop := ∀ j < n, ∀ i < j,
  ((f j : ℤ) - f i) * ((n : ℤ) - j) ≠ ((m : ℤ) - f j) * ((j : ℤ) - i)

instance (n m : ℕ) : Decidable (Adm n m) := by
  unfold Adm
  infer_instance

theorem check : ∀ n < 35, Adm n (f n) ∧ ∀ m < f n, ¬ Adm n m := by
  decide +kernel

theorem key : ∀ n, n < 35 → u n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨hadm, hmin⟩ := check n hn
    have hmem : f n ∈ {m : ℕ | ∀ j < n, ∀ i < j,
        ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((m : ℤ) - u j) * ((j : ℤ) - i)} := by
      intro j hj i hi
      have := hadm j hj i hi
      rw [ih j hj (by omega), ih i (by omega) (by omega)]
      exact this
    apply le_antisymm
    · exact (greedy' n).2 hmem
    · by_contra! hlt
      have hu := (greedy' n).1
      apply hmin (u n) hlt
      intro j hj i hi
      have := hu j hj i hi
      rw [ih j hj (by omega), ih i (by omega) (by omega)] at this
      exact this

theorem two (v i j : ℕ) (hij : i < j) (hj : j < 35) (hi : f i = v) (hjv : f j = v) :
    Set.ncard {n : ℕ | u n = v} = 2 :=
  pair_ncard' hij ((key i (by omega)).trans hi) ((key j hj).trans hjv)

theorem all_small : ∀ v : ℕ, v < 10 → Set.ncard {n : ℕ | u n = v} = 2 := by
  intro v hv
  interval_cases v
  · exact two 0 0 1 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 1 2 3 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 2 7 8 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 3 5 15 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 4 4 11 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 5 9 12 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 6 25 34 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 7 10 16 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 8 6 13 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact two 9 30 31 (by norm_num) (by norm_num) (by decide) (by decide)

end OMA.AuxStep

theorem OMA.solution : OMA.R_mo_338528_R2.H1 := by
  unfold OMA.R_mo_338528_R2.H1
  exact OMA.AuxStep.all_small
