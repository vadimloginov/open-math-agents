import OMAStatements.S_efx_pareto_optimal_allocation_three_types_of_goods
import Mathlib
-- ID: efx-pareto-optimal-allocation-three-types-of-goods
-- UTC: 2026-12-23T20:30:23Z
-- SHA: a08cfa3034e1307c1c2cfbef50853c80d549112d
-- Model: GPT-6

open OMA.S_efx_pareto_optimal_allocation_three_types_of_goods

-- Identical valuations. For heterogeneous valuations, total utility need
-- not be conserved, and the same potential need not decrease.
theorem OMA.partial_1 (n : ℕ) (hn : 1 ≤ n) (m : Fin 3 → ℕ)
    (w : Fin 3 → ℝ) (hw : ∀ c, 0 < w c) :
    ∃ x : Fin n → Fin 3 → ℕ, IsCompleteAllocation m x ∧
      IsEFX (fun _ => w) x ∧ IsParetoOptimal m (fun _ => w) x := by
  classical
  let V (z : Fin 3 → ℕ) := ∑ r, w r * (z r : ℝ)
  let A := {x : Fin n → Fin 3 → ℕ | IsCompleteAllocation m x}
  have fa : A.Finite := by
    apply (Set.finite_Iic (fun (_ : Fin n) => m)).subset
    intro x hx i c
    change x i c ≤ m c
    rw [← (show IsCompleteAllocation m x from hx) c]
    exact Finset.single_le_sum (f := fun k => x k c) (by intros; omega) (Finset.mem_univ i)
  have ne : fa.toFinset.Nonempty := by
    refine ⟨fun i c => if i = (⟨0, hn⟩ : Fin n) then m c else 0, ?_⟩
    rw [Set.Finite.mem_toFinset]
    intro c
    simp
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image fa.toFinset
    (fun z => ∑ i, V (z i) ^ 2) ne
  rw [Set.Finite.mem_toFinset] at hx
  change IsCompleteAllocation m x at hx
  refine ⟨x, hx, ?_, ?_⟩
  · intro i j c hc
    change V (x j) - w c ≤ V (x i)
    by_contra! h
    have hij : i ≠ j := by
      intro e
      subst j
      linarith [hw c]
    let y := fun k r => x k r + (if k = i ∧ r = c then 1 else 0) -
      (if k = j ∧ r = c then 1 else 0)
    have bal (k : Fin n) (r : Fin 3) :
        y k r + (if k = j then (if r = c then 1 else 0) else 0) =
        x k r + (if k = i then (if r = c then 1 else 0) else 0) := by
      by_cases e : r = c
      · subst r
        by_cases f : k = j
        · subst k
          simp [y, Ne.symm hij]
          omega
        · simp [y, f]
      · simp [y, e]
    have hy : IsCompleteAllocation m y := by
      intro r
      have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => bal k r)
      simpa [Finset.sum_add_distrib, hx r] using t
    have val (k : Fin n) :
        V (y k) + (if k = j then w c else 0) =
        V (x k) + (if k = i then w c else 0) := by
      have t := Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun r _ => congrArg (fun z : ℕ => w r * (z : ℝ)) (bal k r))
      by_cases f : k = i <;> by_cases g : k = j <;>
        simpa [V, f, g, mul_add, Finset.sum_add_distrib, mul_ite] using t
    have eq (k : Fin n) : V (y k)^2 = V (x k)^2 +
        (if k = i then 2 * V (x i) * w c + w c ^ 2 else 0) +
        (if k = j then -2 * V (x j) * w c + w c ^ 2 else 0) := by
      have t := val k
      by_cases f : k = i
      · subst k
        simp [hij] at t ⊢
        rw [t]
        ring
      by_cases g : k = j
      · subst k
        simp [f] at t ⊢
        rw [show V (y j) = V (x j) - w c by linarith]
        ring
      simp [f, g] at t ⊢
      rw [t]
    have t := hmin y (by rw [Set.Finite.mem_toFinset]; exact hy)
    simp only [eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at t
    nlinarith [mul_lt_mul_of_pos_right h (hw c)]
  · rintro ⟨y, hy, hle, j, hj⟩
    have total (z : Fin n → Fin 3 → ℕ) (hz : IsCompleteAllocation m z) :
        ∑ k, V (z k) = V m := by
      unfold V
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Nat.cast_sum, show ∀ r, ∑ k, z k r = m r from hz]
    have h : ∑ k, V (x k) < ∑ k, V (y k) :=
      Finset.sum_lt_sum (fun k _ => hle k) ⟨j, Finset.mem_univ _, hj⟩
    rw [total x hx, total y hy] at h
    exact lt_irrefl _ h
#print axioms OMA.partial_1
