import OMAStatements.S_mo_470235
import Mathlib

-- Problem: mo-470235
-- Upstream: https://mathoverflow.net/questions/470235
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_470235.main := by
  intro C _ _ _ X G H
  let : ∀ T : C, Group (T ⟶ X) := G
  let pre {A B : C} (f : A ⟶ B) : (B ⟶ X) →ₙ* (A ⟶ X) :=
    ⟨fun g => f ≫ g, H A B f⟩
  have mul_pre (A B : C) (f : A ⟶ B) (g h : B ⟶ X) :
      f ≫ (g * h) = (f ≫ g) * (f ≫ h) := H A B f g h
  let m : X ⨯ X ⟶ X := prod.fst * prod.snd
  let e : ⊤_ C ⟶ X := 1
  let i : X ⟶ X := (𝟙 X)⁻¹
  have hm (T : C) (g h : T ⟶ X) : prod.lift g h ≫ m = g * h := by
    unfold m
    rw [mul_pre, prod.lift_fst, prod.lift_snd]
  have he (T : C) : terminal.from T ≫ e = 1 :=
    map_one (pre (terminal.from T))
  have hi (T : C) (g : T ⟶ X) : g ≫ i = g⁻¹ := by
    change pre g ((𝟙 X)⁻¹) = _
    rw [map_inv]
    change (g ≫ 𝟙 X)⁻¹ = _
    rw [Category.comp_id]
  refine ⟨(m, e, i), ?_, ?_⟩
  · refine ⟨hm, he, hi, ?_, ?_, ?_, ?_, ?_⟩
    · simp [m, mul_pre, Limits.prod.associator, mul_assoc]
      rw [prod.lift_fst, ← Category.assoc, prod.lift_snd, prod.lift_fst,
        ← Category.assoc, prod.lift_snd, prod.lift_snd]
    · exact (hm _ _ _).trans (by rw [he, one_mul])
    · exact (hm _ _ _).trans (by rw [he, mul_one])
    · exact (hm _ _ _).trans ((inv_mul_cancel (𝟙 X)).trans (he X).symm)
    · exact (hm _ _ _).trans ((mul_inv_cancel (𝟙 X)).trans (he X).symm)
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, _⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have h := ha (X ⨯ X) prod.fst prod.snd
      rw [prod.lift_fst_snd, Category.id_comp] at h
      exact h
    · have h := hb (⊤_ C)
      rw [show terminal.from (⊤_ C) = 𝟙 _ from terminal.hom_ext _ _, Category.id_comp] at h
      exact h
    · simpa [i] using hc X (𝟙 X)
