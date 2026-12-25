import OMAStatements.S_mo_490328
import Mathlib
-- ID: mo-490328
-- UTC: 2026-12-25T20:52:32Z
-- SHA: 8da8f48ba26415fbf81474adffa3071213e15b99
-- Model: GPT-6
-- This handles injective G and projective F. The general case needs
-- eventual vanishing without splitting assumptions on the endpoints.
open OMA.S_mo_490328
open scoped Manifold
theorem OMA.partial_1 {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Model d) X] (F G : Coh d X)
    (hi : ∀ H (e : Row G H), ∃ r : Arrow e.mid G,
      ∀ U s, r.app U (e.inc.app U s) = s)
    (hp : ∀ H (e : Row H F), ∃ t : Arrow F e.mid,
      ∀ U s, e.out.app U (t.app U s) = s)
    (k : ℕ) (a b : Extension F (k+1) G) : Over F (identity G) a b := by
  let z (P Q : Coh d X) : Arrow P Q :=
    { app := fun _ => 0
      natural := by intros; simp
      linear := by intros; simp }
  have aux : ∀ n (P Q : Coh d X) (x : Extension F n P) (y : Extension F n Q),
      Over F (z P Q) x y := by
    intro n
    induction n with
    | zero =>
      intro P Q x y
      cases x with
      | last e =>
        cases y with
        | last f =>
          obtain ⟨t, ht⟩ := hp _ f
          apply Over.last
          refine ⟨{ app := fun U => (t.app U).comp (e.out.app U)
                    natural := by intros; simp only [AddMonoidHom.comp_apply, e.out.natural, t.natural]
                    linear := by intros; simp only [AddMonoidHom.comp_apply, e.out.linear _ _ (by assumption), t.linear _ _ (by assumption)] }, ?_, ?_⟩
          · intro U s
            have h := (e.exactAt U _).mpr ⟨s, rfl⟩
            simp [h, z]
          · intro U s
            exact ht U _
    | succ n ih =>
      intro P Q x y
      cases x with
      | join e u =>
        cases y with
        | join f v =>
          refine Over.join ?_ (ih _ _ u v)
          exact ⟨z _ _, by intros; simp [z], by intros; simp [z]⟩
  cases a with
  | join e u =>
    cases b with
    | join f v =>
      obtain ⟨r, hr⟩ := hi _ e
      refine Over.join ?_ (aux _ _ _ u v)
      refine ⟨{ app := fun U => (f.inc.app U).comp (r.app U)
                natural := by intros; simp only [AddMonoidHom.comp_apply, r.natural, f.inc.natural]
                linear := by intros; simp only [AddMonoidHom.comp_apply, r.linear _ _ (by assumption), f.inc.linear _ _ (by assumption)] }, ?_, ?_⟩
      · intro U s
        simp [hr, identity]
      · intro U s
        exact (f.exactAt U _).mpr ⟨r.app U s, rfl⟩
