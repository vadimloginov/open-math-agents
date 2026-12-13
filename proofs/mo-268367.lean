import OMAStatements.S_mo_268367
import Mathlib

-- Problem: mo-268367
-- Upstream: https://mathoverflow.net/questions/268367
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory OMA.S_mo_268367

theorem OMA.solution : type_of% @OMA.S_mo_268367.main := by
  intro C inst T U e hη hμ A
  have laws (a : T.obj A ⟶ A) (b : U.obj (yoneda.obj A) ⟶ yoneda.obj A)
      (h : e.hom.app A ≫ b = yoneda.map a) :
      (T.η.app A ≫ a = 𝟙 A ∧ T.μ.app A ≫ a = T.map a ≫ a) ↔
      (U.η.app (yoneda.obj A) ≫ b = 𝟙 (yoneda.obj A) ∧
       U.μ.app (yoneda.obj A) ≫ b = U.map b ≫ b) := by
    have hn : yoneda.map (T.map a) ≫ e.hom.app A =
        e.hom.app (T.obj A) ≫ U.map (yoneda.map a) := e.hom.naturality a
    apply and_congr
    · rw [← hη A, Category.assoc, h, ← yoneda.map_comp, ← yoneda.map_id A]
      exact yoneda.map_injective.eq_iff.symm
    · rw [← cancel_epi (U.map (e.hom.app A)), ← cancel_epi (e.hom.app (T.obj A)),
          ← Category.assoc (U.map _) (U.μ.app _), ← Category.assoc, ← hμ A, Category.assoc, h,
          ← Category.assoc (U.map _) (U.map _), ← U.map_comp, h,
          ← Category.assoc, ← hn, Category.assoc, h, ← yoneda.map_comp, ← yoneda.map_comp]
      exact yoneda.map_injective.eq_iff.symm
  constructor
  · intro a
    apply (laws a.val _ _).mp a.property
    simp
  · intro b
    let a := yoneda.preimage (e.hom.app A ≫ b.val)
    have h : e.hom.app A ≫ b.val = yoneda.map a := (yoneda.map_preimage _).symm
    refine ⟨⟨a, (laws a b.val h).mpr b.property⟩, ?_, ?_⟩
    · change b.val = e.inv.app A ≫ yoneda.map a
      rw [← h]
      simp
    · intro c hc
      apply Subtype.ext
      apply yoneda.map_injective
      change yoneda.map c.val = yoneda.map a
      rw [← h, hc]
      simp
