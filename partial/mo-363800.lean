import Mathlib

-- mo-363800
-- UTC: 2026-12-22T10:31:35Z
-- Source: cfcc0c0cd69209c19afd9727c0cdef8424f7f1b9
-- Local statement: 098b4fc15baa1754ede238af41ae32d70017c9e2
-- Model: GPT-6
-- Degree zero is automatic for any map of connected simplicial sets.
-- This gives a finite range criterion, but constructing the model and
-- controlling positive homology in unbounded degrees remain open here.
open CategoryTheory CategoryTheory.Limits Simplicial SSet
universe u

set_option backward.isDefEq.respectTransparency false in
theorem OMA.partial_1 {X Y : SSet.{u}} [X.IsConnected] [Y.IsConnected]
    (f : X ⟶ Y) (R : ModuleCat.{u} ℚ) :
    IsIso (SSet.homologyMap f R 0) := by
  let x : X _⦋0⦌ := Classical.arbitrary _
  let a := (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
    (X.chainComplex R).homologyπ 0
  have ha : a ≫ X.homology₀ε R = 𝟙 R := by simp [a]
  have hi : IsIso a := by
    rw [← isIso_comp_right_iff a (X.homology₀ε R), ha]
    infer_instance
  rw [← isIso_comp_left_iff a, ← isIso_comp_right_iff _ (Y.homology₀ε R)]
  have he : (a ≫ SSet.homologyMap f R 0) ≫ Y.homology₀ε R = 𝟙 R := by
    simp [a, SSet.homologyMap, HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  rw [he]
  infer_instance

theorem OMA.partial_2 {X Y : SSet.{u}} [X.IsConnected] [Y.IsConnected]
    (f : X ⟶ Y) (R : ModuleCat.{u} ℚ) (d : ℕ) [Y.HasDimensionLT d]
    (hx : ∀ n ≥ d, IsZero (X.homology R n))
    (hf : ∀ n : ℕ, 0 < n → n < d → IsIso (SSet.homologyMap f R n)) :
    ∀ n, IsIso (SSet.homologyMap f R n) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact OMA.partial_1 f R
  rcases lt_or_ge n d with h | h
  · exact hf n hn h
  exact (hx n h).isIso (Y.isZero_homology_of_hasDimensionLT R n d h) _

theorem OMA.partial_3 (X : SSet.{u}) [X.IsConnected] (R : ModuleCat.{u} ℚ)
    (hx : ∀ n : ℕ, 0 < n → IsZero (X.homology R n)) :
    ∃ Y : SSet.{u}, Y.IsConnected ∧ (∀ n : ℕ, (Y.nonDegenerate n).Finite) ∧
      ∃ f : X ⟶ Y, ∀ n, IsIso (SSet.homologyMap f R n) := by
  have : (Δ[0] : SSet.{u}).IsConnected := by
    have : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) := by
      refine ⟨fun a b => ?_⟩
      ext i : 1
      exact @Subsingleton.elim (Fin 1) inferInstance _ _
    rw [SSet.isConnected_iff]
    exact ⟨Function.Surjective.subsingleton π₀.mk_surjective, inferInstance⟩
  refine ⟨Δ[0], inferInstance, fun n => Set.toFinite _, stdSimplex.isTerminalObj₀.from X, ?_⟩
  exact OMA.partial_2 _ R 1 hx (by intros; omega)
