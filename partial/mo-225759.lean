import OMAStatements.S_mo_225759
import Mathlib

-- ID: mo-225759
-- UTC: 2026-12-26T13:29:46Z
-- Source: 14857f0bfe4d5d7c040603a792dc054519c120e3
-- Model: GPT-6
-- Straighten a pencil y = b*x to parallel lines y = b, preserving vertical
-- exclusions including x = 0. General homeomorphic complements remain untreated.
open OMA.S_mo_225759
open scoped Manifold ContDiff

theorem OMA.partial_1 (S T : Finset (AffineSubspace ℂ (ℂ × ℂ)))
    (A B : Finset ℂ) (ha : 0 ∈ A)
    (hs : ∀ x y : ℂ, (x,y) ∈ complement S ↔ x ∉ A ∧ ∀ b ∈ B, y ≠ b*x)
    (ht : ∀ x y : ℂ, (x,y) ∈ complement T ↔ x ∉ A ∧ y ∉ B) :
    Nonempty (Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (complement S) (complement T) ∞) := by
  have nz {x : ℂ} (h : x ∉ A) : x ≠ 0 := fun e => h (e.symm ▸ ha)
  have s (p : complement S) := (hs p.val.1 p.val.2).mp p.property
  have t (p : complement T) := (ht p.val.1 p.val.2).mp p.property
  let F : complement S → complement T := fun p =>
    ⟨(p.val.1, p.val.2 / p.val.1), (ht _ _).mpr ⟨(s p).1, fun h =>
      (s p).2 _ h (div_mul_cancel₀ _ (nz (s p).1)).symm⟩⟩
  let G : complement T → complement S := fun p =>
    ⟨(p.val.1, p.val.2 * p.val.1), (hs _ _).mpr ⟨(t p).1, fun b hb e =>
      (t p).2 ((mul_right_cancel₀ (nz (t p).1) e).symm ▸ hb)⟩⟩
  refine ⟨{ toEquiv := ⟨F, G, ?_, ?_⟩, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · intro p
    exact Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ (nz (s p).1)))
  · intro p
    exact Subtype.ext (Prod.ext rfl (mul_div_cancel_right₀ _ (nz (t p).1)))
  · intro p
    apply (ContMDiffAt.subtypeVal_comp_iff (complement T) F p).mp
    apply (contMDiffAt_subtype_iff (f := fun z : ℂ × ℂ => (z.1, z.2 / z.1))).mpr
    apply contMDiffAt_iff_contDiffAt.mpr
    exact (contDiffAt_fst.prodMk (contDiffAt_snd.div contDiffAt_fst (nz (s p).1))).restrict_scalars ℝ
  · intro p
    apply (ContMDiffAt.subtypeVal_comp_iff (complement S) G p).mp
    apply (contMDiffAt_subtype_iff (f := fun z : ℂ × ℂ => (z.1, z.2 * z.1))).mpr
    apply contMDiffAt_iff_contDiffAt.mpr
    exact contDiffAt_fst.prodMk (contDiffAt_snd.mul contDiffAt_fst)
