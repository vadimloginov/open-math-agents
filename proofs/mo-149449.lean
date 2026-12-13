import OMAStatements.S_mo_149449
import Mathlib

-- Problem: mo-149449
-- Upstream: https://mathoverflow.net/questions/149449
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_149449.main := by
  intro V inst mem Code mv eqv imp conj bic allC exC Sat hm he hi hc hb ha hx sep rep
  have combine (P Q R : Prop) (p : P) (q : Q) (r : P → Q → R) : P ∧ Q ∧ R :=
    ⟨p, q, r p q⟩
  have unique (p : V → Prop) :
      (∃ z, ∀ y, p y → y = z) ↔ ∀ u v, p u → p v → u = v := by
    constructor
    · rintro ⟨z, hz⟩ u v hu hv
      exact (hz u hu).trans (hz v hv).symm
    · intro h
      by_cases hp : ∃ y, p y
      · obtain ⟨z, hz⟩ := hp
        exact ⟨z, fun y hy => h y z hy hz⟩
      · exact ⟨Classical.choice inst, fun y hy => (hp ⟨y, hy⟩).elim⟩
  apply combine
  · intro φ ρ h1
    have drop (σ : ℕ → V) (b x : V) :
        Sat φ (Function.update (Function.update σ 1 b) 2 x) ↔
        Sat φ (Function.update σ 2 x) := by
      rw [Function.update_comm (by decide : (1 : ℕ) ≠ 2), h1]
    simp [sep, ha, hx, hb, hc, hm, drop]
  · intro φ ρ h1 h4
    have left (σ : ℕ → V) (z y : V) :
        Sat φ (Function.update (Function.update σ 4 z) 3 y) ↔
        Sat φ (Function.update σ 3 y) := by
      rw [Function.update_comm (by decide : (4 : ℕ) ≠ 3), h4]
    have right (σ : ℕ → V) (b y x : V) :
        Sat φ (Function.update (Function.update (Function.update σ 1 b) 3 y) 2 x) ↔
        Sat φ (Function.update (Function.update σ 2 x) 3 y) := by
      rw [Function.update_comm (by decide : (1 : ℕ) ≠ 3),
          Function.update_comm (by decide : (1 : ℕ) ≠ 2), h1,
          Function.update_comm (by decide : (3 : ℕ) ≠ 2)]
    simp [rep, ha, hx, hi, hb, hc, he, hm, left, right, unique]
  · intro hs hr s r φ ρ
    exact ⟨fun h => (hs φ ρ h).mpr (s φ ρ), fun h k => (hr φ ρ h k).mpr (r φ ρ)⟩
