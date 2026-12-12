import OMAStatements.S_mo_498665
import Mathlib

-- Problem: mo-498665
-- Upstream: https://mathoverflow.net/questions/498665
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_498665

theorem OMA.solution : type_of% @OMA.S_mo_498665.main := by
  intro k _ C _
  constructor
  · intro x y f g
    unfold univTrace
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub,
      ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span ⟨x, y, f, g, rfl⟩
  intro M _ _ τ hτ
  let F : BarZero C →ₗ[k] M := DirectSum.toModule k C.Obj M τ
  have hF (x : C.Obj) (a : C.Hom x x) : F (barZeroIncl C x a) = τ x a :=
    DirectSum.toModule_lof (φ := τ) (M := fun y => C.Hom y y) k x a
  have hker : barBoundary C ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, f, g, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hF, hF, hτ x y f g, sub_self]
  refine ⟨(barBoundary C).liftQ F hker, ?_, ?_⟩
  · intro x
    exact LinearMap.ext (hF x)
  · intro Φ hΦ
    have heq : Φ.comp (barBoundary C).mkQ = F := by
      apply DirectSum.linearMap_ext
      intro x
      exact (hΦ x).trans (LinearMap.ext (hF x)).symm
    apply LinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := (barBoundary C).mkQ_surjective q
    exact LinearMap.congr_fun heq v
