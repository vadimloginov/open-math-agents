import OMAStatements.S_mo_308897
import Mathlib

-- Problem: mo-308897
-- Upstream: https://mathoverflow.net/questions/308897
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_308897
open OMA.S_mo_308897

lemma casesTwo (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hn : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h (σ 0) with a | a <;> rcases h (σ 1) with b | b
  · exact (hn (a.trans b.symm)).elim
  · left
    ext i
    fin_cases i <;> simp [a, b]
  · right
    ext i
    fin_cases i <;> simp [a, b]
  · exact (hn (a.trans b.symm)).elim

variable (P E : Type) [AddCommGroup P] [Ring E] [StarRing E]

lemma fixed (x : s2Invariants P E) :
    x.val.2.1 = x.val.1 ∧ star x.val.2.2 = x.val.2.2 := by
  have h := x.property (Equiv.swap 0 1)
  simp [s2Act] at h
  exact ⟨congrArg Prod.fst h, congrArg (fun z => z.2.2) h⟩

def equivFixed : s2Invariants P E ≃+ P × selfAdjoint E where
  toFun x := (x.val.1, ⟨x.val.2.2, (fixed P E x).2⟩)
  invFun y := ⟨picPullback P E y, by
    intro σ
    change s2Act σ (y.1, y.1, y.2.val) = _
    unfold s2Act
    split
    · rfl
    · rw [show star y.2.val = y.2.val from y.2.property]
      rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Prod.ext (fixed P E x).1.symm rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl

def character {k : Type} [Field k] (e : kˣ) (he : e * e = 1) :
    Equiv.Perm (Fin 2) →* kˣ where
  toFun σ := if σ 0 = 0 then 1 else e
  map_one' := by simp
  map_mul' σ τ := by
    rcases casesTwo σ with rfl | rfl <;> rcases casesTwo τ with rfl | rfl <;>
      simp [he]

end OMA.Aux_mo_308897

open OMA.S_mo_308897 OMA.Aux_mo_308897 in
theorem OMA.solution : type_of% @OMA.S_mo_308897.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P E _ _ _
    refine ⟨?_, fun _ => rfl, ?_, ⟨equivFixed P E⟩⟩
    · intro σ τ x
      rcases casesTwo σ with rfl | rfl <;> rcases casesTwo τ with rfl | rfl <;>
        simp [s2Act]
    · intro σ x y
      unfold s2Act
      split <;> simp
  · intro P E _ _ _
    let f := equivFixed P E
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y h
      exact f.symm.injective (Subtype.ext h)
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (f.symm y).property
      · intro hx
        exact ⟨f ⟨x, hx⟩, congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)⟩
    · intro y
      refine Prod.ext rfl (Subtype.ext ?_)
      exact congrArg (y.2.val + ·) y.2.property
    · intro x
      apply Prod.ext <;> try apply Prod.ext
      all_goals simp [picPullback, picNorm, s2Act, add_comm x.1 x.2.1]
  · intro k _ h
    constructor
    · refine ⟨1, character (-1 : kˣ) (by simp), ?_⟩
      intro he
      have hh := congrArg (fun χ : Equiv.Perm (Fin 2) →* kˣ =>
        (χ (Equiv.swap 0 1) : k)) he
      simp [character] at hh
      exact h (by linear_combination hh)
    · intro e he
      refine ⟨character e he, by simp [character, he], ?_⟩
      intro χ hχ
      ext σ
      rcases casesTwo σ with rfl | rfl
      · simp
      · simp [character, mul_right_cancel (hχ.trans he.symm)]
  · intro E _ _ _ φ
    have inj : Function.Injective (fun x : E => 2 * x) := by
      intro x y h
      simpa only [invOf_mul_cancel_left] using congrArg (fun z : E => ⅟(2 : E) * z) h
    let a := ⅟(2 : E) * (φ + star φ)
    have ha : 2 * a = φ + star φ := mul_invOf_cancel_left _ _
    have sa : star a = a := by
      apply inj
      dsimp only
      rw [two_mul, ← star_add, ← two_mul, ha, star_add, star_star, add_comm]
    rw [two_mul] at ha
    have sb : star (φ - a) = -(φ - a) := by
      rw [star_sub, sa, show star φ = a + a - φ by rw [ha]; abel]
      abel
    refine ⟨(⟨a, sa⟩, ⟨φ - a, sb⟩), show a + (φ - a) = φ by abel, ?_⟩
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ h
    change x + y = φ at h
    change star x = x at hx
    change star y = -y at hy
    have hx' : x = a := by
      apply inj
      dsimp only
      rw [two_mul, two_mul, ha, ← h, star_add, hx, hy]
      abel
    exact Prod.ext (Subtype.ext hx') (Subtype.ext (show y = φ - a by rw [← h, ← hx']; abel))
