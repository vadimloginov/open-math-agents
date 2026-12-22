import OMAStatements.S_mo_32182
import Mathlib

-- ID: mo-32182
-- UTC: 2026-12-22T17:00:39Z
-- Source: acdf32d73db7744bdeadda518b12bb3b82996c81
-- Upstream: 97d0ca267cad0a4a108f55c221603da6add4fbed
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_32182.main := by
  intro A C δ Q R _
  constructor
  · intro h
    refine ⟨fun p => {t | (t.1.val.1, t.2.val.1) ∈ δ p.val.1 ∧
                           (t.1.val.2, t.2.val.2) ∈ δ p.val.2}, ?_, ?_⟩
    · intro p
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.1
      · rintro ⟨a, x'⟩ hx
        obtain ⟨b, y', hy, hq, hr⟩ := h p.property hx
        exact ⟨(⟨(a, b), hq⟩, ⟨(x', y'), hr⟩), ⟨hx, hy⟩, rfl⟩
    · rintro p _ ⟨t, ht, rfl⟩
      exact ht.2
  · rintro ⟨γ, h₁, h₂⟩ x y hxy a x' hx
    let p : {p : A × A // R p.1 p.2} := ⟨(x, y), hxy⟩
    change (a, x') ∈ δ p.val.1 at hx
    rw [← h₁ p] at hx
    obtain ⟨t, ht, he⟩ := hx
    change (t.1.val.1, t.2.val.1) = (a, x') at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨t.1.val.2, t.2.val.2, h₂ p ⟨t, ht, rfl⟩, t.1.property, t.2.property⟩
