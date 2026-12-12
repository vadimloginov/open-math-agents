import OMAStatements.S_mo_394677
import Mathlib

-- Problem: mo-394677
-- Upstream: https://mathoverflow.net/questions/394677
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_394677.main := by
  classical
  intro α
  let f : Multiset α ≃ Multiplicative (α →₀ ℕ) :=
    Multiset.toFinsupp.toEquiv.trans Multiplicative.ofAdd
  have zero : f 0 = 1 := congrArg Multiplicative.ofAdd Multiset.toFinsupp_zero
  have add (s t : Multiset α) : f (s + t) = f s * f t :=
    congrArg Multiplicative.ofAdd (Multiset.toFinsupp_add s t)
  have single (a : α) : f {a} = Multiplicative.ofAdd (Finsupp.single a 1) :=
    congrArg Multiplicative.ofAdd (Multiset.toFinsupp_singleton a)
  have unit (s : Multiset α) : IsUnit (f s) ↔ s = 0 := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨t, ht⟩ := f.surjective (↑u⁻¹)
      have h : s + t = 0 := f.injective (by rw [add, ← hu, ht, zero]; exact u.val_inv)
      have hc := congrArg Multiset.card h
      rw [Multiset.card_add, Multiset.card_zero] at hc
      exact Multiset.card_eq_zero.mp (by omega)
    · rintro rfl
      rw [zero]
      exact isUnit_one
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨s, hs⟩ := f.surjective u.val
    have h := (unit s).mp (hs.symm ▸ u.isUnit)
    apply Units.ext
    rw [← hs, h, zero]
    rfl
  · intro x
    obtain ⟨s, rfl⟩ := f.surjective x
    rw [irreducible_iff, unit]
    constructor
    · rintro ⟨hn, hd⟩
      induction s using Multiset.induction_on with
      | empty => exact (hn rfl).elim
      | cons a t _ =>
        have h := hd (show f (a ::ₘ t) = f {a} * f t by rw [← add, Multiset.singleton_add])
        rw [unit, unit] at h
        have ht : t = 0 := h.resolve_left (by simp)
        exact ⟨a, by rw [ht]; exact single a⟩
    · rintro ⟨a, ha⟩
      have hs := f.injective (ha.trans (single a).symm)
      subst s
      refine ⟨by simp, ?_⟩
      intro x y h
      obtain ⟨t, rfl⟩ := f.surjective x
      obtain ⟨v, rfl⟩ := f.surjective y
      rw [← add] at h
      have hc := congrArg Multiset.card (f.injective h)
      rw [Multiset.card_singleton, Multiset.card_add] at hc
      rw [unit, unit, ← Multiset.card_eq_zero, ← Multiset.card_eq_zero]
      omega
  · intro x
    have prod (s : Multiset α) :
        (s.map fun a => Multiplicative.ofAdd (Finsupp.single a 1)).prod = f s := by
      induction s using Multiset.induction_on with
      | empty => simp [zero]
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih, ← single, ← add, Multiset.singleton_add]
    obtain ⟨s, rfl⟩ := f.surjective x
    exact ⟨s, (prod s).symm, fun t ht => f.injective ((prod t).symm.trans ht.symm)⟩
