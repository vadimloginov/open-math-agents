import OMAStatements.S_mo_76767
import Mathlib

-- Problem: mo-76767
-- Upstream: https://mathoverflow.net/questions/76767
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_76767.main := by
  intro K _ TX _ _ _ TY _ _ _ dπ
  have surj : (∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) →
      Function.Surjective dπ := by
    rintro ⟨ds, h⟩ y
    exact ⟨ds y, LinearMap.congr_fun h y⟩
  have dim (h : Function.Surjective dπ) :
      Module.finrank K (LinearMap.ker dπ) + Module.finrank K TY = Module.finrank K TX := by
    rw [add_comm]
    have hr : LinearMap.range dπ = ⊤ := LinearMap.range_eq_top.mpr h
    have e := dπ.finrank_range_add_finrank_ker
    rw [hr, finrank_top] at e
    exact e
  constructor
  · intro hs
    have h := surj hs
    exact ⟨h, dim h, Nat.eq_sub_of_add_eq (dim h)⟩
  · intro h
    have hn : ¬ Function.Surjective dπ := fun hs =>
      (Nat.ne_of_lt h) (Nat.eq_sub_of_add_eq (dim hs)).symm
    exact ⟨hn, fun hs => hn (surj hs)⟩
