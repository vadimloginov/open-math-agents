import OMAStatements.S_mo_8729
import Mathlib

-- ID: mo-8729
-- UTC: 2026-12-22T15:36:03Z
-- SHA: 49d821a590c74600f220238c26236b6b5a550a2b
-- Upstream main: cee0e357ad49e19a3286257048c9c82ffae1857b
-- Model: GPT-6
-- It remains to rule out such a split family for some m,n > 1.
open OMA.S_mo_8729 ContinuousMap

theorem OMA.partial_1 {m n : ℕ} (a : Sphere m)
    (e : C(Sphere m, Sphere m) ≃ₜ C(Sphere n, Sphere n)) :
    ∃ F : C(Sphere m, C(Sphere n, Sphere n)),
      ∃ R : C(C(Sphere n, Sphere n), Sphere m), Function.LeftInverse R F ∧
        ∀ (X : Type) [TopologicalSpace X] (f g : C(X, Sphere m)),
        (F.comp f).Homotopic (F.comp g) ↔ f.Homotopic g := by
  let F : C(Sphere m, C(Sphere n, Sphere n)) := ContinuousMap.comp ⟨e, e.continuous⟩ const'
  let R : C(C(Sphere n, Sphere n), Sphere m) :=
    ⟨fun h => e.symm h a, by fun_prop⟩
  have h : Function.LeftInverse R F := by
    intro x
    change e.symm (e (const _ x)) a = x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨F, R, h, ?_⟩
  intro X t f g
  have hr (k : C(X, Sphere m)) : R.comp (F.comp k) = k :=
    ContinuousMap.ext fun x => h (k x)
  constructor
  · intro p
    simpa only [hr] using (Homotopic.refl R).comp p
  · exact (Homotopic.refl F).comp
