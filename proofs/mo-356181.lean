import OMAStatements.S_mo_356181
import Mathlib

-- Problem: mo-356181
-- Upstream: https://mathoverflow.net/questions/356181
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_356181
namespace OMA.Aux_mo_356181

theorem localCriterion (R : Type) [Ring R] (J : R → Prop)
    (hj : IsTwoSidedIdeal J) (hp : ¬ J 1) :
    IsUniqueMaxIdeal J ↔ ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1 := by
  constructor
  · intro h r hr
    have L : IsLeftIdeal (fun x => ∃ a, a * r = x) := by
      refine ⟨⟨0, zero_mul _⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a+b, add_mul _ _ _⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, neg_mul _ _⟩
      · rintro b _ ⟨a, rfl⟩
        exact ⟨b*a, mul_assoc _ _ _⟩
    have D : IsRightIdeal (fun x => ∃ a, r * a = x) := by
      refine ⟨⟨0, mul_zero _⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a+b, mul_add _ _ _⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, mul_neg _ _⟩
      · rintro b _ ⟨a, rfl⟩
        exact ⟨a*b, (mul_assoc _ _ _).symm⟩
    obtain ⟨a, ha⟩ : ∃ a, a * r = 1 := by
      by_contra hn
      exact hr (h.2.2.1 _ L hn r ⟨1, one_mul _⟩)
    obtain ⟨b, hb⟩ : ∃ b, r * b = 1 := by
      by_contra hn
      exact hr (h.2.2.2 _ D hn r ⟨1, mul_one _⟩)
    exact ⟨a, by rwa [left_inv_eq_right_inv ha hb], ha⟩
  · intro h
    refine ⟨hj, hp, ?_, ?_⟩
    · intro I hi hn x hx
      by_contra he
      obtain ⟨s, _, hs⟩ := h x he
      exact hn (hs ▸ hi.2.2.2 s x hx)
    · intro I hi hn x hx
      by_contra he
      obtain ⟨s, hs, _⟩ := h x he
      exact hn (hs ▸ hi.2.2.2 s x hx)

open scoped ComplexConjugate
structure D where
  a : ℂ
  b : ℂ

noncomputable section
instance : Add D := ⟨fun x y => ⟨x.a+y.a, x.b+y.b⟩⟩
instance : Neg D := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Zero D := ⟨⟨0,0⟩⟩
instance : One D := ⟨⟨1,0⟩⟩
instance : Mul D := ⟨fun x y => ⟨x.a*y.a, x.a*y.b + x.b*conj y.a⟩⟩

lemma addD (x y : D) : x+y = D.mk (x.a+y.a) (x.b+y.b) := rfl
lemma mulD (x y : D) : x*y = D.mk (x.a*y.a) (x.a*y.b + x.b*conj y.a) := rfl
lemma negD (x : D) : -x = D.mk (-x.a) (-x.b) := rfl
lemma zeroD : (0 : D) = D.mk 0 0 := rfl
lemma oneD : (1 : D) = D.mk 1 0 := rfl

instance : Ring D := by
  apply Ring.ofMinimalAxioms
  all_goals intros; simp [addD, mulD, negD, zeroD, oneD, mul_add, add_mul, mul_assoc, add_assoc,
    add_comm, add_left_comm]

def J (x : D) := x.a = 0

lemma unitsD (x : D) (hx : ¬ J x) : ∃ y : D, x*y = 1 ∧ y*x = 1 := by
  change x.a ≠ 0 at hx
  have hc : conj x.a ≠ 0 := by simp [hx]
  refine ⟨⟨x.a⁻¹, -x.b / (x.a * conj x.a)⟩, ?_⟩
  simp [mulD, oneD, hx]
  field_simp
  simp

lemma idealD : IsTwoSidedIdeal J := by
  constructor
  · refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp_all [J, addD, negD, mulD]
  · refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp_all [J, addD, negD, mulD]

lemma factors (x : D) (hx : x ≠ 0) (s : D) (hs : J s) :
    (∃ r, r*x = s) ∧ (∃ r, x*r = s) := by
  by_cases h : J x
  · obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := s
    simp only [J] at h hs
    subst a c
    have hb : b ≠ 0 := by simpa [zeroD] using hx
    refine ⟨⟨⟨d/b,0⟩, ?_⟩, ⟨⟨conj (d/b),0⟩, ?_⟩⟩ <;>
      simp [mulD, hb, mul_div_cancel₀]
  · obtain ⟨y, hy, hy'⟩ := unitsD x h
    exact ⟨⟨s*y, by rw [mul_assoc, hy', mul_one]⟩,
      ⟨y*s, by rw [← mul_assoc, hy, one_mul]⟩⟩

def e : D := ⟨0,1⟩
lemma en : e ≠ 0 := by simp [e, zeroD]

lemma minimal : IsUniqueMinIdeal J := by
  refine ⟨idealD, ⟨e, rfl, en⟩, ?_, ?_⟩
  · rintro I hi ⟨x, hx, hn⟩ s hs
    obtain ⟨r, hr⟩ := (factors x hn s hs).1
    exact hr ▸ hi.2.2.2 r x hx
  · rintro I hi ⟨x, hx, hn⟩ s hs
    obtain ⟨r, hr⟩ := (factors x hn s hs).2
    exact hr ▸ hi.2.2.2 r x hx

lemma noBi : ¬ ∃ f : D → D, IsBimoduleQuotIso J J f := by
  rintro ⟨f, L, R⟩
  have hn : f 1 ≠ 0 := fun h => one_ne_zero (show (1 : ℂ) = 0 from (L.2.2.2.1 1).mp h)
  have hc (r : D) : r * f 1 = f 1 * r := by
    rw [← L.2.2.1, ← R.2.2.1, mul_one, one_mul]
  have eq := congrArg D.b (hc ⟨Complex.I,0⟩)
  have ha := L.1 1
  generalize f 1 = z at eq hn ha
  obtain ⟨a,b⟩ := z
  change a = 0 at ha
  simp [mulD] at eq
  have hb : b = 0 := by
    apply (mul_eq_zero.mp (show Complex.I * b = 0 by
      linear_combination (norm := ring) eq / 2)).resolve_left Complex.I_ne_zero
  exact hn (by simp [zeroD, hb, ha])

end
end OMA.Aux_mo_356181

open OMA.Aux_mo_356181

theorem OMA.solution : type_of% @OMA.S_mo_356181.main := by
  refine ⟨localCriterion, ?_, D, inferInstance, J,
    (localCriterion D J idealD (show (1 : ℂ) ≠ 0 from one_ne_zero)).2 unitsD,
    minimal, ?_, ?_, noBi⟩
  · intro A inst K S f h
    refine ⟨h, h.1, h.2.1, ?_, h.2.2.2⟩
    intro r x
    rw [mul_comm x r, h.2.2.1, mul_comm]
  · refine ⟨fun x => x*e, fun x => idealD.1.2.2.2 x e rfl, fun x y => add_mul x y e,
      fun r x => mul_assoc r x e, ?_, fun s hs => (factors e en s hs).1⟩
    intro x
    simp [J, e, mulD, zeroD]
  · refine ⟨fun x => e*x, fun x => idealD.2.2.2.2 x e rfl, fun x y => mul_add e x y,
      fun r x => (mul_assoc e x r).symm, ?_, fun s hs => (factors e en s hs).2⟩
    intro x
    simp [J, e, mulD, zeroD]
