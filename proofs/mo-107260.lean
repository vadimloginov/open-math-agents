import OMAStatements.S_mo_107260
import Mathlib

-- Problem: mo-107260
-- Upstream: https://mathoverflow.net/questions/107260
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_107260.main := by
  intro F _ n hn
  let i : Fin n := ⟨0, hn⟩
  have hs (c : Fˣ) :
      (Matrix.GeneralLinearGroup.scalar (Fin n) c).val =
        c.val • (1 : Matrix (Fin n) (Fin n) F) := by
    change Matrix.scalar (Fin n) c.val = _
    ext j k
    by_cases h : j = k <;> simp [Matrix.scalar_apply, h]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · intro A
    rw [MonoidHom.mem_range]
    exact exists_congr fun c => by rw [Units.ext_iff, hs, eq_comm]
  · have hinj : Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) (R := F)) := by
      intro a b hab
      rw [Units.ext_iff, hs, hs] at hab
      apply Units.ext
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) F => M i i) hab
    exact ⟨(MonoidHom.ofInjective hinj).symm⟩
