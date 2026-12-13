import OMAStatements.S_mo_444332
import Mathlib

-- Problem: mo-444332
-- Upstream: https://mathoverflow.net/questions/444332
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_444332.main := by
  constructor
  · intro k _ E _ _ d hsub hiso
    have propagate (r : ℕ) (hr : 2 ≤ r) (p q : ℤ)
        (h : Subsingleton (E 2 p q)) : Subsingleton (E r p q) := by
      induction r, hr using Nat.le_induction with
      | base => exact h
      | succ n _ ih => exact hsub n p q ih
    have finish (hd : ∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, d r p q = 0) :
        ∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, Nonempty (E r p q ≃ₗ[k] E 2 p q) := by
      intro r hr p q
      induction r, hr using Nat.le_induction with
      | base => exact ⟨LinearEquiv.refl k _⟩
      | succ n hn ih =>
        obtain ⟨e⟩ := hiso n p q (hd n hn p q) (by
          intro x
          rw [hd n hn]
          rfl)
        exact ⟨e.trans ih.some⟩
    constructor
    · rintro ⟨a, ha⟩
      refine (fun hd => And.intro hd (finish hd)) ?_
      intro r hr p q
      apply LinearMap.ext
      intro x
      by_cases h : q = a
      · exact (propagate r hr _ _ (ha (p + r) (q - r + 1) (by omega))).elim _ _
      · rw [(propagate r hr p q (ha p q h)).elim x 0, map_zero, map_zero]
    · rintro ⟨a, ha⟩
      refine (fun hd => And.intro hd (finish hd)) ?_
      intro r hr p q
      apply LinearMap.ext
      intro x
      by_cases h : p = a ∨ p = a + 1
      · exact (propagate r hr _ _ (ha (p + r) (q - r + 1) (by omega) (by omega))).elim _ _
      · rw [(propagate r hr p q (ha p q (by omega) (by omega))).elim x 0, map_zero, map_zero]
  · intro k _
    let B := fun p q : ℤ => 0 ≤ p ∧ p ≤ 2 ∧ 0 ≤ q ∧ q ≤ 1
    let E := fun (_ : ℕ) (p q : ℤ) => PLift (B p q) → k
    let d : ∀ r p q, E r p q →ₗ[k] E r (p + r) (q - r + 1) :=
      fun r p q => if h : B p q then
        { toFun := fun f _ => f ⟨h⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      else 0
    refine ⟨E, fun _ _ _ => inferInstance, fun _ _ _ => inferInstance, d, ?_, ?_⟩
    · intro r p q h
      constructor
      intro f g
      funext x
      have hx := x.down
      unfold B at hx
      omega
    · intro h
      have e := DFunLike.congr_fun h (fun _ => (1 : k))
      have t := congrFun e ⟨(show B (0 + (2 : ℕ)) (1 - (2 : ℕ) + 1) by norm_num [B])⟩
      simp [d, B] at t
      exact one_ne_zero t
