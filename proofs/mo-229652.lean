import OMAStatements.S_mo_229652
import Mathlib
-- ID: mo-229652
-- UTC: 2026-12-22T15:10:17Z
-- SHA: b599db6279cc3d269ca80267ed15d0dd83e12396
-- Model: GPT-6

open OMA.S_mo_229652

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229652.main) := by
  intro h
  let M : VonNeumannAlgebra ℂ :=
    { toStarSubalgebra := ⊤
      centralizer_centralizer' := by
        ext x
        exact ⟨fun _ => trivial, fun _ y hy => (hy x (by trivial)).symm⟩ }
  have hp : IsSupport M 1 1 := by
    refine ⟨one_mem M, .one _, rfl, ?_⟩
    intro q _ _ hq
    rw [mul_one]
    ext
    exact hq
  have hq : IsSupport M (-1) 1 := by
    refine ⟨one_mem M, .one _, rfl, ?_⟩
    intro q hmem hproj he
    apply hp.2.2.2 q hmem hproj
    simpa using he
  have hr : IsSupport M (1 + -1) 0 := by
    exact ⟨zero_mem M, .zero _, by simp, fun q _ _ _ => mul_zero q⟩
  have he := (h ℂ M 1 (-1) 1 1 0 hp hq hr).1
  simp at he
