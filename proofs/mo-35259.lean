import OMAStatements.S_mo_35259
import Mathlib

-- Problem: mo-35259
-- Upstream: https://mathoverflow.net/questions/35259
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_35259.main := by
  intro n w
  unfold OMA.S_mo_35259.permutohedron
  let s := Set.range fun σ : Equiv.Perm (Fin n) => w ∘ σ
  have hc := convex_convexHull ℝ s
  refine ⟨⟨w, subset_convexHull ℝ s ⟨Equiv.refl _, rfl⟩⟩,
    (Set.finite_range _).isCompact_convexHull ℝ, hc, ?_, ?_⟩
  · intro τ
    suffices h : convexHull ℝ s ⊆ {x | x ∘ τ ∈ convexHull ℝ s} from
      fun _ hx => h hx
    apply convexHull_min
    · rintro _ ⟨σ, rfl⟩
      exact subset_convexHull ℝ s ⟨τ.trans σ, rfl⟩
    · intro x hx y hy a b ha hb hab
      exact hc (x := x ∘ τ) hx (y := y ∘ τ) hy ha hb hab
  · suffices h : convexHull ℝ s ⊆ {x | ∑ i, x i = ∑ i, w i} from
      fun _ hx => h hx
    apply convexHull_min
    · rintro _ ⟨σ, rfl⟩
      exact Equiv.sum_comp σ w
    · intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
      rw [hx, hy, ← add_mul, hab, one_mul]
