import OMAStatements.S_mo_226619
import Mathlib

-- Problem: mo-226619
-- Upstream: https://mathoverflow.net/questions/226619
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Matrix


open OMA.S_mo_226619

theorem OMA.solution : type_of% @OMA.S_mo_226619.main := by
  intro n hn
  let I := ZMod (n + 1)
  have small (k : ℕ) (hk : k < n + 1) (hp : 0 < k) : (k : ZMod (n+1)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk, hp.ne'] at this
  have one : (1 : I) ≠ 0 := by simpa using small 1 (by omega) (by omega)
  have two : (1 : I) + 1 ≠ 0 := by simpa [one_add_one_eq_two] using small 2 (by omega) (by omega)
  have action (v : I → ℝ) (i : I) :
      (affineCartanA n *ᵥ v) i = 2 * v i - v (i + 1) - v (i - 1) := by
    have a : i + 1 ≠ i := by simpa using one
    have b : i - 1 ≠ i := by simpa using one
    have c : i + 1 ≠ i - 1 := by
      intro h
      have hh := sub_add_cancel i (1 : I)
      rw [← h, add_assoc] at hh
      exact two (add_left_cancel (hh.trans (add_zero i).symm))
    change (∑ j : I, affineCartanA n i j * v j) = _
    calc
      _ = ∑ j : I, ((if j = i then 2 * v i else 0) -
          (if j = i + 1 then v (i + 1) else 0) -
          (if j = i - 1 then v (i - 1) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          simp [affineCartanA, a.symm, b.symm]
        by_cases u : j = i + 1
        · subst j
          simp [affineCartanA, a, a.symm, c]
        by_cases w : j = i - 1
        · subst j
          simp [affineCartanA, b, b.symm, c.symm]
        simp [affineCartanA, h, Ne.symm h, u, w]
      _ = _ := by simp [Finset.sum_sub_distrib]
  have energy (v : I → ℝ) :
      dotProduct v (affineCartanA n *ᵥ v) = ∑ i : I, (v (i+1) - v i)^2 := by
    let f := fun i : I => v i * (v i - v (i-1))
    calc
      _ = (∑ i : I, v i * (v i - v (i+1))) + ∑ i : I, f i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [action]
        dsimp [f]
        ring
      _ = _ := by
        rw [← Equiv.sum_comp (Equiv.addRight (1 : I)) f, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [f, Equiv.coe_addRight, add_sub_cancel_right]
        ring
  have ker : LinearMap.ker (Matrix.toLin' (affineCartanA n)) =
      Submodule.span ℝ ({fun _ => (1 : ℝ)} : Set (I → ℝ)) := by
    ext v
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have z := (energy v).symm
      rw [h, dotProduct_zero] at z
      have step (i : I) : v (i+1) = v i := by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z i
          (Finset.mem_univ _)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
      have nat (k : ℕ) : v (k : I) = v 0 := by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, step, ih]
      refine ⟨v 0, ?_⟩
      funext i
      simpa [I] using (nat i.val).symm
    · rintro ⟨r, rfl⟩
      funext i
      rw [action]
      simp
      ring
  refine ⟨?_, fun v => (energy v).symm ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _), ker, ?_⟩
  · ext i j
    have h : (i = j + 1 ∨ i = j - 1) ↔ (j = i + 1 ∨ j = i - 1) := by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
      tauto
    simp only [Matrix.transpose_apply, affineCartanA, h, (show j = i ↔ i = j from eq_comm)]
  · rw [ker]
    apply finrank_span_singleton
    intro h
    simpa using congrFun h 0
