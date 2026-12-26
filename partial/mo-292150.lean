import OMAStatements.S_mo_292150
import Mathlib

-- ID: mo-292150
-- UTC: 2026-12-26T10:30:14Z
-- Source: 33b699cc25a311ed596efcaa42bd1d8d23c68b9a
-- Model: GPT-6

-- Boundary gluing for a free right action, in particular X = S² and G = SU(2).
-- One still needs the slice models, the regular trivialization, control of
-- the two boundary factors up to extension, and the flag manifold comparison.
theorem OMA.partial_1 {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [Group G] (f : X × G ≃ₜ X × G)
    (h : ∀ x y z, f (x, y * z) = ((f (x, y)).1, (f (x, y)).2 * z)) :
    ∃ (e : X ≃ₜ X) (a : C(X, G)), ∀ x y, f (x, y) = (e x, a x * y) := by
  have hf (x : X) (y : G) : f (x, y) = ((f (x, 1)).1, (f (x, 1)).2 * y) := by
    simpa using h x 1 y
  have hi (x : X) (y : G) : (f.symm (x, y)).1 = (f.symm (x, 1)).1 := by
    obtain ⟨⟨u,v⟩, huv⟩ := f.surjective (x, 1)
    have hv : f (u, v * y) = (x, y) := by rw [h, huv]; simp
    rw [← hv, ← huv, f.symm_apply_apply, f.symm_apply_apply]
  refine ⟨{ toFun := fun x => (f (x, 1)).1
            invFun := fun x => (f.symm (x, 1)).1
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop },
          ⟨fun x => (f (x, 1)).2, by fun_prop⟩, hf⟩
  · intro x
    change (f.symm ((f (x, 1)).1, 1)).1 = x
    rw [← hi _ (f (x, 1)).2, Prod.mk.eta, f.symm_apply_apply]
  · intro x
    exact (congrArg Prod.fst (hf (f.symm (x, 1)).1 (f.symm (x, 1)).2)).symm.trans
      (congrArg Prod.fst (f.apply_symm_apply (x, 1)))

