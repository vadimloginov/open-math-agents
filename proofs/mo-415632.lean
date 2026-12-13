import OMAStatements.S_mo_415632
import Mathlib

-- Problem: mo-415632
-- Upstream: https://mathoverflow.net/questions/415632
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial Module

theorem OMA.solution : type_of% @OMA.S_mo_415632.main := by
  let I : Ideal ℤ[X] := Ideal.span {X, 2}
  let x : I := ⟨X, Ideal.subset_span (by simp)⟩
  let t : I := ⟨2, Ideal.subset_span (by simp)⟩
  let F : ℤ[X] →ₗ[ℤ[X]] Dual ℤ[X] I :=
    (LinearMap.id : ℤ[X] →ₗ[ℤ[X]] ℤ[X]).smulRight I.subtype
  have bij : Function.Bijective F := by
    constructor
    · intro a b h
      have hh : a * X = b * X := DFunLike.congr_fun h x
      exact mul_right_cancel₀ X_ne_zero hh
    · intro f
      have rel (y : I) : (y : ℤ[X]) * f x = X * f y := by
        change (y : ℤ[X]) • f x = (X : ℤ[X]) • f y
        rw [← map_smul, ← map_smul]
        congr 1
        apply Subtype.ext
        exact mul_comm (y : ℤ[X]) X
      have d : (X : ℤ[X]) ∣ 2 * f x := ⟨f t, rel t⟩
      have nd : ¬ (X : ℤ[X]) ∣ 2 := by
        rw [X_dvd_iff]
        norm_num
      obtain ⟨a, ha⟩ := (prime_X.dvd_or_dvd d).resolve_left nd
      refine ⟨a, ?_⟩
      apply LinearMap.ext
      intro y
      change a * (y : ℤ[X]) = f y
      apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
      rw [← rel, ha]
      ring
  let e := LinearEquiv.ofBijective F bij
  let u : Dual ℤ[X] (Dual ℤ[X] I) ≃ₗ[ℤ[X]] ℤ[X] :=
    e.dualMap.trans (LinearMap.ringLmapEquivSelf _ _ _)
  refine ⟨ℤ[X], inferInstance, inferInstance, inferInstance, I, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨e.symm.trans
      ((LinearMap.ringLmapEquivSelf _ _ _).symm.trans u.dualMap)⟩, ⟨?_⟩⟩
  intro v
  let w := v.trans u
  obtain ⟨a, ha⟩ := bij.2 w.toLinearMap
  obtain ⟨y, hy⟩ := w.surjective 1
  have h : a * (y : ℤ[X]) = 1 := (DFunLike.congr_fun ha y).trans hy
  have hm : (1 : ℤ[X]) ∈ I := h ▸ I.mul_mem_left a y.property
  obtain ⟨b, c, hc⟩ := Ideal.mem_span_pair.mp hm
  have hh := congrArg (evalRingHom (0 : ℤ)) hc
  simp at hh
  omega
