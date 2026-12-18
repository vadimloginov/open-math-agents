import OMAStatements.S_mo_156577
import Mathlib

-- Problem: mo-156577
-- Upstream: https://mathoverflow.net/questions/156577
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_156577 in
theorem OMA.solution : type_of% @OMA.S_mo_156577.main := by
  refine ⟨⟨{
    K := Bool, zero := false, one := true, add := xor, mul := and
    add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
    add_comm := fun a b => by cases a <;> cases b <;> rfl
    zero_add := fun a => by cases a <;> rfl
    add_self := fun a => by cases a <;> rfl
    mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
    mul_comm := fun a b => by cases a <;> cases b <;> rfl
    one_mul := fun a => by cases a <;> rfl
    zero_mul := fun a => by cases a <;> rfl
    left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
    one_ne_zero := Bool.noConfusion
    inv_exists := fun a h => by
      cases a
      · exact absurd rfl h
      · exact ⟨true, rfl⟩
    mul_eq_zero := fun a b h => by
      cases a <;> cases b
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h Bool.noConfusion }⟩, ?_⟩
  intro k
  have add_zero' : ∀ a, k.add a k.zero = a := by
    intro a; rw [k.add_comm]; exact k.zero_add a
  have mul_zero' : ∀ a, k.mul a k.zero = k.zero := by
    intro a; rw [k.mul_comm]; exact k.zero_mul a
  have eqa : ∀ a b, k.add a b = k.zero → a = b := by
    intro a b h
    calc a = k.add a (k.add b b) := by rw [k.add_self, add_zero']
      _ = k.add (k.add a b) b := by rw [k.add_assoc]
      _ = b := by rw [h, k.zero_add]
  have sq0 : ∀ a, k.mul a a = k.zero → a = k.zero := by
    intro a h; rcases k.mul_eq_zero a a h with h | h <;> exact h
  have onE0 : ∀ p : Point k, onE k p → p.2 = (k.zero, k.zero) := by
    intro p h
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    simp only [onE, plus, times, Prod.mk.injEq, k.zero_add, add_zero', k.zero_mul,
      mul_zero'] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    simp only [mul_zero', add_zero'] at h2
    simp [h2]
  have onD0 : ∀ p : Point k, onD k p → p.2 = (k.zero, k.zero) := by
    intro p h
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    simp only [onD, plus, times, Prod.mk.injEq, k.zero_add, add_zero', k.zero_mul,
      mul_zero'] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    simp only [mul_zero', add_zero'] at h2
    simp [h2]
  have invDeq : ∀ p q, invD k p q → p = q := by
    intro p q ⟨hp, _, h1, h2⟩
    have e := onD0 p hp
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := q
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [plus, times, Prod.mk.injEq, k.zero_add, add_zero', k.zero_mul,
      mul_zero'] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    rfl
  have ex : ∃ p q, invE k p q ∧ p ≠ q := by
    refine ⟨((k.one, k.zero), (k.zero, k.zero)), ((k.one, k.one), (k.zero, k.zero)),
      ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [onE, plus, times, Prod.mk.injEq, k.zero_add, add_zero', k.zero_mul,
        mul_zero', and_self]
    · simp only [onE, plus, times, Prod.mk.injEq, k.zero_add, add_zero', k.zero_mul,
        mul_zero', and_self]
    · simp only [plus, times, Prod.mk.injEq, add_zero', k.one_mul, k.add_self, and_self]
    · simp only [plus, times, Prod.mk.injEq, add_zero', k.one_mul, mul_zero', k.add_self,
        and_self]
    · intro h
      simp only [Prod.mk.injEq] at h
      exact k.one_ne_zero h.1.2.symm
  refine ⟨⟨?_, ?_⟩, invDeq, ex, ?_, ?_⟩
  · intro x y z h1 h2 h3
    rcases k.mul_eq_zero x z h2 with hx | hz
    · subst hx
      rw [k.zero_mul, add_zero'] at h1
      rw [k.zero_mul, k.zero_add] at h3
      rcases k.mul_eq_zero y z h1 with hy | hz
      · subst hy
        rw [k.zero_mul, k.zero_add] at h3
        exact ⟨rfl, rfl, sq0 z h3⟩
      · subst hz
        rw [mul_zero', add_zero'] at h3
        exact ⟨rfl, sq0 y h3, rfl⟩
    · subst hz
      rw [mul_zero', k.zero_add] at h1
      have hx := sq0 x h1
      subst hx
      rw [k.zero_mul, mul_zero', add_zero', add_zero'] at h3
      exact ⟨rfl, sq0 y h3, rfl⟩
  · intro x y z hx hz hy
    exact ⟨sq0 x hx, sq0 y hy, sq0 z hz⟩
  · rintro ⟨f, hinj, hinv⟩
    obtain ⟨p, q, hpq, hne⟩ := ex
    apply hne
    apply hinj p q hpq.1 hpq.2.1
    have h := hinv p q hpq
    simp only [plus, Prod.mk.injEq] at h
    exact Prod.ext (eqa _ _ h.1) (eqa _ _ h.2)
  · rintro ⟨f, hinj, hinv⟩
    obtain ⟨p, q, hpq, hne⟩ := ex
    exact hne (hinj p q hpq.1 hpq.2.1 (invDeq _ _ (hinv p q hpq)))
