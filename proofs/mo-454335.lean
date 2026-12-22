import OMAStatements.S_mo_454335
import Mathlib

-- ID: mo-454335
-- UTC: 2026-12-22T16:13:09Z
-- Source: 4155832de016fdd343f1b475f988a116ae2c9fbe
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro R _ I _ _ inj X ess
  constructor
  · intro extend φ
    let g := φ.comp X.subtype
    let A := X.comap g
    let h : A →ₗ[R] X := (g.comp A.subtype).codRestrict X (fun a => a.property)
    obtain ⟨f, hf⟩ := extend A h
    let d := g - X.subtype.comp f
    have hd : LinearMap.range d ⊓ X = ⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨⟨x, rfl⟩, hx⟩ := (Submodule.mem_inf.mp hy)
      have ha : x ∈ A := by
        change g x ∈ X
        change g x - (f x : I) ∈ X at hx
        simpa using X.add_mem hx (f x).property
      rw [Submodule.mem_bot]
      change g x - (f x : I) = 0
      exact sub_eq_zero.mpr (congrArg X.subtype (hf ⟨x, ha⟩)).symm
    have hz : LinearMap.range d = ⊥ := by
      by_contra hn
      exact ess _ hn hd
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : d ⟨x, hx⟩ ∈ LinearMap.range d := ⟨_, rfl⟩
    rw [hz, Submodule.mem_bot] at hx0
    change φ x - (f ⟨x, hx⟩ : I) = 0 at hx0
    rw [sub_eq_zero.mp hx0]
    exact (f ⟨x, hx⟩).property
  · intro stable A h
    obtain ⟨φ, hφ⟩ := inj.out (X.subtype.comp A.subtype)
      (X.subtype_injective.comp A.subtype_injective) (X.subtype.comp h)
    refine ⟨(φ.comp X.subtype).codRestrict X (fun x => stable φ ⟨x, x.property, rfl⟩), ?_⟩
    intro a
    exact Subtype.ext (hφ a)
