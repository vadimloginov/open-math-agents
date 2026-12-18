import OMAStatements.S_mo_284348
import Mathlib

-- Problem: mo-284348
-- Upstream: https://mathoverflow.net/questions/284348
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_284348.main := by
  intro V _ _ _ hV ι I N F hI hN
  obtain ⟨c, hc⟩ := hN
  have hmap : ∀ x ∈ OMA.S_mo_284348.fixedKernel I N, F x ∈ OMA.S_mo_284348.fixedKernel I N := by
    intro x hx
    refine ⟨by rw [hc, hx.1, map_zero, smul_zero], fun i => ?_⟩
    obtain ⟨j, hj⟩ := hI i
    rw [hj, hx.2 j]
  let f := F.toLinearMap.restrict hmap
  have finj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact F.injective this
  refine ⟨LinearEquiv.ofInjectiveEndo f finj, fun x => rfl, ?_⟩
  intro n b
  intro A
  have hn : Module.finrank ℂ (OMA.S_mo_284348.fixedKernel I N) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hle : n ≤ 2 := hn ▸ hV ▸ Submodule.finrank_le _
  have hdet : A.det ≠ 0 := by
    show (LinearMap.toMatrix b b _).det ≠ 0
    rw [LinearMap.det_toMatrix]
    exact (LinearEquiv.isUnit_det' _).ne_zero
  have hiff : n = 2 ↔ N = 0 ∧ ∀ i, I i = LinearMap.id := by
    constructor
    · intro h2
      have htop : OMA.S_mo_284348.fixedKernel I N = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hn, hV, h2])
      have hx : ∀ x, x ∈ OMA.S_mo_284348.fixedKernel I N := fun x => htop ▸ Submodule.mem_top
      exact ⟨LinearMap.ext fun x => (hx x).1, fun i => LinearMap.ext fun x => (hx x).2 i⟩
    · rintro ⟨h1, h2⟩
      have htop : OMA.S_mo_284348.fixedKernel I N = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact ⟨by rw [h1]; rfl, fun i => by rw [h2]; rfl⟩
      rw [← hn, htop, finrank_top, hV]
  refine ⟨hle, hiff, hdet, ?_, ?_, ?_⟩
  · intro t
    interval_cases n
    · simp [Matrix.det_fin_zero]
    · simp [Matrix.trace_fin_one]; ring
    · simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  · intro h0; subst h0; simp [Matrix.trace]
  · intro h1; subst h1
    rw [Matrix.trace_fin_one]; rw [Matrix.det_fin_one] at hdet; exact hdet
