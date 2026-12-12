import OMAReductions.R_oeis_a281146_R1
import Mathlib

-- Step oeis-a281146.R1.H2: hypothesis H2 of reduction oeis-a281146.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a281146


namespace OMA.AuxStep
open OMA.S_oeis_a281146

def lit (n d : ℕ) : Prop :=
  d = 0 ∨ (0 < n ∧ n < d) ∨ (d % 2 = 0 ∧ d + 2 ≤ n)

lemma evolve (n d : ℕ) :
    lit (n+1) d ↔
    (¬ lit n (d+1) ∧ (d = 0 ∨ ¬ lit n (d-1))) ∨
    (lit n d ∧ lit n (d+1) ∧ (d = 0 ∨ lit n (d-1))) := by
  unfold lit
  by_cases h : d = 0
  · subst d
    simp
    omega
  · have h₁ : (d+1)%2 + d%2 = 1 := by omega
    have h₂ : (d-1)%2 + d%2 = 1 := by omega
    omega

lemma rule (c a b e f : Bool) :
    Nat.testBit 515 (c.toNat + 2 * (a.toNat + b.toNat + e.toNat + f.toNat)) = true ↔
    (¬ a = true ∧ ¬ b = true ∧ ¬ e = true ∧ ¬ f = true) ∨
    (c = true ∧ a = true ∧ b = true ∧ e = true ∧ f = true) := by
  cases c <;> cases a <;> cases b <;> cases e <;> cases f <;> decide

lemma neighbors (x y : ℤ) (P : ℕ → Prop) :
    (P ((x-1).natAbs + y.natAbs) ∧ P ((x+1).natAbs + y.natAbs) ∧
     P (x.natAbs + (y-1).natAbs) ∧ P (x.natAbs + (y+1).natAbs)) ↔
    P (x.natAbs + y.natAbs + 1) ∧
    (x.natAbs + y.natAbs = 0 ∨ P (x.natAbs + y.natAbs - 1)) := by
  generalize ha : (x-1).natAbs + y.natAbs = a
  generalize hb : (x+1).natAbs + y.natAbs = b
  generalize he : x.natAbs + (y-1).natAbs = e
  generalize hf : x.natAbs + (y+1).natAbs = f
  generalize hd : x.natAbs + y.natAbs = d
  constructor
  · rintro ⟨pa,pb,pe,pf⟩
    have pick (k : ℕ) (hk : k = a ∨ k = b ∨ k = e ∨ k = f) : P k := by
      rcases hk with rfl|rfl|rfl|rfl <;> assumption
    refine ⟨pick _ (by omega), ?_⟩
    by_cases h : d = 0
    · exact Or.inl h
    · exact Or.inr (pick _ (by omega))
  · rintro ⟨hp,hm⟩
    have pick (k : ℕ) (hk : k = d+1 ∨ (d ≠ 0 ∧ k = d-1)) : P k := by
      rcases hk with rfl|⟨h,rfl⟩
      · exact hp
      · exact hm.resolve_left h
    exact ⟨pick _ (by omega), pick _ (by omega), pick _ (by omega), pick _ (by omega)⟩

lemma patternAt (n : ℕ) (x y : ℤ) :
    state n x y = true ↔ lit n (x.natAbs + y.natAbs) := by
  induction n generalizing x y with
  | zero => simp [state, lit]
  | succ n ih =>
    rw [state, rule, evolve]
    simp only [ih]
    rw [neighbors x y (fun k => ¬ lit n k), neighbors x y (lit n)]

lemma shift (n : ℕ) (hn : 3 ≤ n) : a (n+2) = 10^(n+2) + a n := by
  have h0 : state (n+2) 0 0 = true := (patternAt _ _ _).2 (Or.inl rfl)
  have h1 : state (n+2) 1 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [patternAt] at h
    simp [lit] at h
  unfold a
  rw [show n+2+1 = 2+(n+1) by omega, Finset.sum_range_add]
  congr 1
  · simp [Finset.sum_range_succ, h0, h1]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hs : state (n+2) (↑(2+j : ℕ)) 0 = state n (↑j) 0 := by
      apply Bool.eq_iff_iff.mpr
      rw [patternAt, patternAt]
      simp only [Int.natAbs_natCast, Int.natAbs_zero, Nat.add_zero, lit]
      omega
    rw [hs, show n+2-(2+j) = n-j by omega]

lemma oddValue (k : ℕ) : (a (2*k+3) : ℚ) = 100 * (10^(2*k+3) - 10) / 99 := by
  induction k with
  | zero =>
    have h : a 3 = 1000 := by decide
    norm_num [h]
  | succ k ih =>
    rw [show 2*(k+1)+3 = 2*k+3+2 by omega, shift _ (by omega)]
    push_cast
    rw [ih, pow_add _ _ 2]
    ring

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a281146_R1.H2 := by
  unfold OMA.R_oeis_a281146_R1.H2
  intro n hn ho
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2*k+3 := ⟨(n-3)/2, by omega⟩
  exact OMA.AuxStep.oddValue k
