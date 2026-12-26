import OMAStatements.S_mo_339762
import Mathlib
-- mo-339762
-- UTC: 2026-12-26T00:00:05Z
-- SHA: 3a16ea2307bd5a5489530016140d8cbc48e2c17b
-- Model: GPT-6
-- Necessary condition: the commutators with smooth functions anticommute.
-- It remains to construct such a complex with the prescribed cohomology
-- or exhibit a bundle where this is impossible.
open Bundle OMA.S_mo_339762

set_option maxHeartbeats 800000 in
theorem OMA.partial_1
    {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : M → Type} [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
    (d : ∀ k : ℕ, EValuedForm m M V E k →ₗ[ℝ] EValuedForm m M V E (k + 1))
    (ho : ∀ k, IsDiffOpOrderOne (d k)) (hs : ∀ k η, d (k+1) (d k η) = 0)
    (k : ℕ) (f g : SmoothFun m M) (η : EValuedForm m M V E k) :
    let σ := fun (i : ℕ) (a : SmoothFun m M) (u : EValuedForm m M V E i) =>
      d i (smulFun a u) - smulFun a (d i u)
    σ (k+1) f (σ k g η) + σ (k+1) g (σ k f η) = 0 := by
  have sub (i : ℕ) (a : SmoothFun m M) (u v : EValuedForm m M V E i) :
      smulFun a (u - v) = smulFun a u - smulFun a v := by
    suffices (smulFun a (u - v)).toFun = (smulFun a u - smulFun a v).toFun by
      have inj : Function.Injective (@EValuedForm.toFun m M _ _ V _ _ E _ _ _ _ _ _ _ _ i) := by
        intro a b h; cases a; cases b; congr
      exact inj this
    funext x
    exact smul_sub (a.val x) (u.toFun x) (v.toFun x)
  have zero (i : ℕ) (a : SmoothFun m M) :
      smulFun a (0 : EValuedForm m M V E i) = 0 := by
    simpa using sub i a 0 0
  have mul (a b : SmoothFun m M) (u : EValuedForm m M V E (k+1)) :
      smulFun a (smulFun b u) = smulFun (mulFun a b) u := by
    have inj : Function.Injective (@EValuedForm.toFun m M _ _ V _ _ E _ _ _ _ _ _ _ _ (k+1)) := by
      intro x y h; cases x; cases y; congr
    apply inj
    funext x
    exact (mul_smul (a.val x) (b.val x) (u.toFun x)).symm
  have comm : mulFun g f = mulFun f g := Subtype.ext (funext fun x => mul_comm (g.val x) (f.val x))
  have A := congrArg (d (k+1)) (ho k f g η)
  have B := ho (k+1) f g (d k η)
  dsimp only
  simp only [sub, mul, comm, map_sub, map_add, hs, zero, map_zero] at A B ⊢
  linear_combination (norm := abel) -A - B
