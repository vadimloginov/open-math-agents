import OMAStatements.S_mo_133771
import Mathlib
-- ID: mo-133771
-- UTC: 2026-12-23T16:03:32Z
-- SHA: f08375248bc516d48ac65ab0622820cb107592b1
-- Model: GPT-6
-- Obstruction levels are closed under taking multiples, so factorial levels suffice.
-- Existence of an obstruction level for an everywhere locally soluble curve remains open here.
open AlgebraicGeometry CategoryTheory OMA.S_mo_133771
open scoped Classical
variable {C : Scheme.{0}} (sC : C ⟶ Spec (.of ℚ))
  [IsProper sC] [GeometricallyIntegral sC]
  (D_P : OMA.S_mo_133771.Div sC ℚ)

theorem OMA.partial_1 {n m : ℕ} (h : n ∣ m) (c : ContinuousJacCocycle sC m) :
    ∃ d : ContinuousJacCocycle sC n, ∀ (K : Type) [Field K] [CharZero K]
      (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K),
      ArisesFromLocalPoint sC K D_P m ι c → ArisesFromLocalPoint sC K D_P n ι d := by
  obtain ⟨k, rfl⟩ := h
  let d : ContinuousJacCocycle sC n := {
    toFun := fun g => k • c.toFun g
    deg_zero := fun g => by rw [map_nsmul, c.deg_zero, smul_zero]
    torsion := fun g => by rw [← mul_smul]; exact c.torsion g
    locally_constant := by
      intro g
      obtain ⟨U, hU, hu⟩ := c.locally_constant g
      refine ⟨U, hU, fun t ht => ?_⟩
      rw [← smul_sub]
      exact (principalSubgroup sC ℚ).nsmul_mem (hu t ht) k
    cocycle := by
      intro g t
      rw [map_nsmul, ← smul_add, ← smul_sub]
      exact (principalSubgroup sC ℚ).nsmul_mem (c.cocycle g t) k }
  refine ⟨d, ?_⟩
  intro K _ _ ι hlocal
  obtain ⟨Q, E, hE, hmul, hg⟩ := hlocal
  refine ⟨Q, k • E, by rw [map_nsmul, hE, smul_zero], ?_, ?_⟩
  · rw [← mul_smul]
    exact hmul
  · intro g
    change mapDiv sC ι (k • c.toFun _) - _ ∈ _
    rw [map_nsmul, map_nsmul, ← smul_sub, ← smul_sub]
    exact (principalSubgroup sC K).nsmul_mem (hg g) k

theorem OMA.partial_2 {n m : ℕ} (h : n ∣ m) (hn :
        ∀ c : ContinuousJacCocycle sC n,
          (∃ (p : ℕ) (_ : Fact p.Prime),
            ∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure (Padic p),
              ¬ ArisesFromLocalPoint sC (Padic p) D_P n ι c) ∨
          (∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure ℝ,
            ¬ ArisesFromLocalPoint sC ℝ D_P n ι c)) :
        ∀ c : ContinuousJacCocycle sC m,
          (∃ (p : ℕ) (_ : Fact p.Prime),
            ∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure (Padic p),
              ¬ ArisesFromLocalPoint sC (Padic p) D_P m ι c) ∨
          (∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure ℝ,
            ¬ ArisesFromLocalPoint sC ℝ D_P m ι c) := by
  intro c
  obtain ⟨d, hd⟩ := OMA.partial_1 sC D_P h c
  rcases hn d with ⟨p, hp, H⟩ | H
  · exact Or.inl ⟨p, hp, fun ι hloc => H ι (hd _ ι hloc)⟩
  · exact Or.inr fun ι hloc => H ι (hd _ ι hloc)

