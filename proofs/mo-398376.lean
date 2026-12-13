import OMAStatements.S_mo_398376
import Mathlib

-- Problem: mo-398376
-- Upstream: https://mathoverflow.net/questions/398376
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_398376.main := by
  intro H inst
  let V := lp (fun _ : H ⊕ ℕ => ℂ) 2
  let e (h : H) := Equiv.sumCongr (Equiv.mulLeft h⁻¹) (Equiv.refl ℕ)
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  let π (h : H) : V →ₗᵢ[ℂ] V :=
    { toFun := fun f => ⟨fun i => f (e h i), memℓp_gen
        (((lp.memℓp f).summable hp).comp_injective (e h).injective)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := by
        intro f
        rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
        exact congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal))
          ((e h).tsum_eq (fun i => ‖f i‖ ^ (2 : ENNReal).toReal)) }
  let vanish {α : Type} (j : α → H ⊕ ℕ) : Submodule ℂ V :=
    { carrier := {f | ∀ a, f (j a) = 0}
      zero_mem' := fun _ => rfl
      add_mem' := by
        intro f g hf hg a
        change f (j a) + g (j a) = 0
        rw [hf a, hg a, add_zero]
      smul_mem' := by
        intro c f hf a
        change c • f (j a) = 0
        rw [hf a, smul_zero] }
  refine ⟨π, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_,
    vanish Sum.inr, vanish Sum.inl, ?_, ?_, ?_⟩
  · intro f
    apply lp.ext
    funext i
    cases i with
    | inl x =>
      change f (Sum.inl ((1 : H)⁻¹ * x)) = f (Sum.inl x)
      simp
    | inr => rfl
  · intro g h f
    apply lp.ext
    funext i
    cases i with
    | inl x =>
      change f (Sum.inl ((g * h)⁻¹ * x)) = f (Sum.inl (h⁻¹ * (g⁻¹ * x)))
      rw [mul_inv_rev, mul_assoc]
    | inr => rfl
  · intro f hf g hg
    rw [lp.inner_eq_tsum]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    rintro (x | n)
    · rw [hg x, inner_zero_right]
    · rw [hf n, inner_zero_left]
  · intro h
    refine ⟨fun f hf n => hf n, ?_⟩
    intro g hg
    apply lp.ext
    funext i
    cases i with
    | inl x => exact (hg (h⁻¹ * x)).trans (hg x).symm
    | inr => rfl
  · intro f
    let u : H ⊕ ℕ → ℂ := Sum.elim (fun x => f (Sum.inl x)) (fun _ => 0)
    have hu : Memℓp u 2 := by
      apply (lp.memℓp f).mono'
      rintro (x | n)
      · exact le_rfl
      · change ‖(0 : ℂ)‖ ≤ ‖f (Sum.inr n)‖
        rw [norm_zero]
        exact norm_nonneg _
    let v : V := ⟨u, hu⟩
    refine ⟨v, fun _ => rfl, f - v, ?_, (add_sub_cancel _ _).symm⟩
    intro x
    exact sub_self (f (Sum.inl x))
