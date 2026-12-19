import OMAStatements.S_mo_270431
import Mathlib

-- Problem: mo-270431
-- Upstream: https://mathoverflow.net/questions/270431
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open TopologicalSpace
open scoped Distributions


namespace OMA.Sol270431
open OMA.S_mo_270431

theorem green_iff {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)] (P : D) (δ G : Kern Ω)
    (hδ : Diagonal δ) : Green P G ↔ P • G = δ := by
  constructor
  · intro h
    ext f g
    rw [h, hδ]
  · intro h f g
    rw [h, hδ]

theorem retr_ext {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)] (P : D) (δ : Kern Ω)
    (r s : ((Kern Ω × D) ⧸ Rel P δ) →ₗ[D] Kern Ω)
    (h1 : ∀ u, r ((Rel P δ).mkQ (u,0)) = s ((Rel P δ).mkQ (u,0)))
    (h2 : r ((Rel P δ).mkQ (0,1)) = s ((Rel P δ).mkQ (0,1))) : r = s := by
  apply Submodule.linearMap_qext
  apply LinearMap.prod_ext
  · apply LinearMap.ext
    intro u
    exact h1 u
  · apply LinearMap.ext_ring
    exact h2

theorem cyc_ext {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)] (P : D)
    (r s : (D ⧸ Cyclic P) →ₗ[D] Kern Ω)
    (h : r ((Cyclic P).mkQ 1) = s ((Cyclic P).mkQ 1)) : r = s := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext_ring
  exact h

end OMA.Sol270431

theorem OMA.solution : type_of% @OMA.S_mo_270431.main := by
  intro D _ Ω _ P δ hδ
  refine ⟨fun G => ?_, fun G hG H => ?_⟩
  · rw [OMA.Sol270431.green_iff P δ G hδ]
    let L : (OMA.S_mo_270431.Kern Ω × D) →ₗ[D] OMA.S_mo_270431.Kern Ω :=
      LinearMap.fst D _ _ + (LinearMap.toSpanSingleton D _ G).comp (LinearMap.snd D _ _)
    constructor
    · intro h
      have hk : OMA.S_mo_270431.Rel P δ ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simp [L, h]
      refine ⟨(OMA.S_mo_270431.Rel P δ).liftQ L hk, ⟨fun u => by simp [L], by simp [L]⟩, ?_⟩
      intro s hs
      apply OMA.Sol270431.retr_ext
      · intro u
        rw [hs.1 u]
        simp [L]
      · rw [hs.2]
        simp [L]
    · rintro ⟨r, ⟨h1, h2⟩, _⟩
      have h0 : (OMA.S_mo_270431.Rel P δ).mkQ (δ, -P) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span rfl
      have e : ((δ, -P) : OMA.S_mo_270431.Kern Ω × D) = (δ, 0) + (-P) • ((0 : OMA.S_mo_270431.Kern Ω), (1 : D)) := by
        simp
      have := congrArg r h0
      rw [e, map_add, map_smul, map_add, map_smul, h1, h2, map_zero] at this
      rw [neg_smul, add_neg_eq_zero] at this
      exact this.symm
  · rw [OMA.Sol270431.green_iff P δ G hδ] at hG
    rw [OMA.Sol270431.green_iff P δ H hδ]
    constructor
    · intro hH
      have hk : OMA.S_mo_270431.Cyclic P ≤ LinearMap.ker (LinearMap.toSpanSingleton D _ (H - G)) := by
        rw [Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simp [smul_sub, hH, hG]
      refine ⟨(OMA.S_mo_270431.Cyclic P).liftQ _ hk, by simp, ?_⟩
      intro s hs
      apply OMA.Sol270431.cyc_ext
      rw [← sub_eq_of_eq_add' hs]
      simp
    · rintro ⟨f, hf, _⟩
      have h0 : (OMA.S_mo_270431.Cyclic P).mkQ P = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span rfl
      have e : (OMA.S_mo_270431.Cyclic P).mkQ P = P • (OMA.S_mo_270431.Cyclic P).mkQ 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      have := congrArg f h0
      rw [e, map_smul, map_zero] at this
      rw [hf, smul_add, this, add_zero, hG]
