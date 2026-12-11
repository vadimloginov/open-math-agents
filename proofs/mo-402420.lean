import OMAStatements.S_mo_402420
import Mathlib

-- Problem: mo-402420
-- Upstream: https://mathoverflow.net/questions/402420
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_402420

open OMA.S_mo_402420

private theorem omit_absent (a0 : Rat) (ps : List (Rat × Rat))
    (h : ∀ p ∈ ps, p.1 ≠ a0) (z : Rat) :
    mlOmit a0 ps z = mlSum ps z := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, c⟩ := p
    have ha : a ≠ a0 := h (a, c) (by simp)
    rw [mlOmit, if_neg ha, mlSum, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

private theorem split_sum (ps : List (Rat × Rat)) (hd : distinctPoles ps)
    (a0 c0 : Rat) (hp : (a0, c0) ∈ ps) (z : Rat) :
    mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z := by
  induction ps with
  | nil => simp at hp
  | cons p ps ih =>
    obtain ⟨a, c⟩ := p
    change (∀ q ∈ ps, q.1 ≠ a) ∧ distinctPoles ps at hd
    rcases List.mem_cons.mp hp with he | ht
    · cases he
      simp only [mlSum, mlOmit, if_true, omit_absent _ _ hd.1]
    · have ha : a ≠ a0 := Ne.symm (hd.1 (a0, c0) ht)
      rw [mlSum, mlOmit, if_neg ha, ih hd.2 ht]
      exact add_left_comm _ _ _

private theorem dot_nonneg (g : Nat) (h : Fin g → Int) : 0 ≤ dotG g h h := by
  induction g with
  | zero => simp [dotG]
  | succ k ih =>
    rw [dotG]
    exact add_nonneg (mul_self_nonneg _) (ih _)

private theorem dot_zero_of_left (g : Nat) (h w : Fin g → Int)
    (hh : ∀ i, h i = 0) : dotG g h w = 0 := by
  induction g with
  | zero => rfl
  | succ k ih =>
    rw [dotG, hh, zero_mul, zero_add]
    exact ih _ _ (fun i => hh i.castSucc)

private theorem dot_self_zero (g : Nat) (h : Fin g → Int)
    (hz : dotG g h h = 0) : ∀ i, h i = 0 := by
  induction g with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    let restricted : Fin k → Int := fun i => h i.castSucc
    change h (Fin.last k) * h (Fin.last k) + dotG k restricted restricted = 0 at hz
    have hlast : h (Fin.last k) = 0 := by
      have hsq : h (Fin.last k) * h (Fin.last k) = 0 :=
        le_antisymm (by linarith [dot_nonneg k restricted]) (mul_self_nonneg _)
      exact (mul_eq_zero.mp hsq).elim id id
    have hrest : dotG k restricted restricted = 0 := by
      simpa [hlast] using hz
    exact Fin.lastCases hlast (ih restricted hrest)

end OMA.Aux_mo_402420

open OMA.S_mo_402420 OMA.Aux_mo_402420 in
theorem OMA.solution : type_of% @OMA.S_mo_402420.main := by
  refine ⟨⟨split_sum, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨dot_nonneg, ?_, ?_⟩⟩
  · intro _ _ _ _ _ _ _ hp
    exact sub_ne_zero.mpr hp.symm
  · intro ω1 ω2 η1 η2 h cs
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hn
      have hη1 := (mul_eq_zero.mp h1).resolve_left hn
      have hη2 := (mul_eq_zero.mp h2).resolve_left hn
      exact h (by simp [hη1, hη2])
    · intro hs
      simp [hs]
  · intro c hc
    simpa [sumInt] using hc
  · intro c
    simp [sumInt]
  · intro g h
    exact ⟨dot_self_zero g h, dot_zero_of_left g h h⟩
  · intro g h
    exact ⟨fun hz => dot_self_zero g h (hz h), fun hh w => dot_zero_of_left g h w hh⟩
