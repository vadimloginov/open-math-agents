import OMAStatements.S_mo_343502
import Mathlib

-- Problem: mo-343502
-- Upstream: https://mathoverflow.net/questions/343502
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_343502.main := by
  intro Z D G _ _ _ V _ _ P _
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hq hirr
    have : Nontrivial V := hirr.1
    have hscal : ∀ z, ∃ c : ℂ, ∀ v, ρ (P.π (z, 1)) v = c • v := by
      intro z
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ (P.π (z, 1)))
      refine ⟨μ, ?_⟩
      have hW := hirr.2 (Module.End.eigenspace (ρ (P.π (z, 1))) μ) (by
        intro g v hv
        obtain ⟨⟨z', d'⟩, rfl⟩ := P.onto g
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        have hc : P.π (z, 1) * P.π (z', d') = P.π (z', d') * P.π (z, 1) := by
          rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_comm z z', mul_one, one_mul]
        rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, hv, map_smul])
      rcases hW with h | h
      · exact absurd h hμ
      · intro v
        have : v ∈ Module.End.eigenspace (ρ (P.π (z, 1))) μ := by rw [h]; trivial
        exact Module.End.mem_eigenspace_iff.mp this
    choose c hc using hscal
    obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
    have hne : ∀ z, c z ≠ 0 := by
      intro z h0
      have := hc z (ρ (P.π (z⁻¹, 1)) v0)
      rw [h0, zero_smul, ← Module.End.mul_apply, ← map_mul, ← map_mul, Prod.mk_mul_mk,
        mul_inv_cancel, mul_one, show ((1:Z),(1:D)) = 1 from rfl, map_one, map_one, Module.End.one_apply] at this
      exact hv0 this
    have h1 : c 1 = 1 := by
      have := hc 1 v0
      rw [show ((1:Z),(1:D)) = 1 from rfl, map_one, map_one, Module.End.one_apply] at this
      have h2 : (1 : ℂ) • v0 = c 1 • v0 := by rw [one_smul]; exact this
      exact (smul_left_injective ℂ hv0 h2).symm
    have hmul : ∀ z z', c (z * z') = c z * c z' := by
      intro z z'
      have := hc (z * z') v0
      have e : P.π (z * z', 1) = P.π (z, 1) * P.π (z', 1) := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one]
      rw [e, map_mul, Module.End.mul_apply, hc z', map_smul, hc z, smul_smul, mul_comm (c z')] at this
      exact smul_left_injective ℂ hv0 this.symm
    let χ : Z →* ℂˣ :=
      { toFun := fun z => Units.mk0 (c z) (hne z)
        map_one' := by ext; simp [h1]
        map_mul' := by intro a b; ext; simp [hmul] }
    let σ : D →* Module.End ℂ V := ρ.comp (P.π.comp (MonoidHom.inr Z D))
    have hR : ∀ z d v, ρ (P.π (z, d)) v = (χ z : ℂ) • σ d v := by
      intro z d v
      have e : P.π (z, d) = P.π (z, 1) * P.π (1, d) := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      rw [e, map_mul, Module.End.mul_apply, hc]
      rfl
    refine ⟨χ, σ, ⟨?_, ?_, ?_, ?_⟩, hR⟩
    · obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v0 ≠ 0 := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v0).mp hcon)
      obtain ⟨n, a, b, hab⟩ := hq v0 φ
      have hmem : (fun z => ∑ i, (b i).val 1 • (a i).val z) ∈ P.rz := by
        have : (fun z => ∑ i, (b i).val 1 • (a i).val z) = ∑ i, (b i).val 1 • (a i).val := by
          funext z; simp
        rw [this]
        exact Subalgebra.sum_mem _ (fun i _ => Subalgebra.smul_mem _ (a i).2 _)
      have : (fun z => (χ z : ℂ)) = (φ v0)⁻¹ • (fun z => ∑ i, (b i).val 1 • (a i).val z) := by
        funext z
        have := hab z 1
        rw [hc, map_smul] at this
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        show c z = _
        have e2 : ∑ i, (b i).val 1 * (a i).val z = c z * φ v0 := by
          rw [this]; simp [mul_comm]
        rw [e2]
        field_simp
      rw [this]
      exact Subalgebra.smul_mem _ hmem _
    · intro v l
      obtain ⟨n, a, b, hab⟩ := hq v l
      have : (fun d => l (σ d v)) = ∑ i, (a i).val 1 • (b i).val := by
        funext d
        have := hab 1 d
        rw [hR] at this
        simp only [map_one, Units.val_one, one_smul] at this
        rw [this]; simp
      rw [this]
      exact Subalgebra.sum_mem _ (fun i _ => Subalgebra.smul_mem _ (b i).2 _)
    · refine ⟨hirr.1, fun W hW => hirr.2 W ?_⟩
      intro g v hv
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      rw [hR]
      exact W.smul_mem _ (hW d v hv)
    · intro z d h v
      rw [← hR, h, map_one, Module.End.one_apply]
  · intro χ σ hC
    obtain ⟨hχ, hrat, hirr, hk⟩ := hC
    let f : Z × D →* Module.End ℂ V :=
      { toFun := fun p => (χ p.1 : ℂ) • σ p.2
        map_one' := by ext; simp
        map_mul' := by
          intro p q; ext v
          simp [Module.End.mul_apply, smul_smul, mul_comm] }
    have hk1 : ∀ p, P.π p = 1 → f p = 1 := by
      intro p h; ext v; exact hk p.1 p.2 h v
    have hf : ∀ p q, P.π p = P.π q → f p = f q := by
      intro p q h
      have h' : P.π (p * q⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
      calc f p = f (p * q⁻¹ * q) := by rw [inv_mul_cancel_right]
        _ = f (p * q⁻¹) * f q := map_mul _ _ _
        _ = f q := by rw [hk1 _ h', one_mul]
    let s := Function.surjInv P.onto
    have hs : ∀ g, P.π (s g) = g := Function.surjInv_eq P.onto
    let ρ : G →* Module.End ℂ V :=
      { toFun := fun g => f (s g)
        map_one' := by
          show f (s 1) = 1
          rw [hf (s 1) 1 (by rw [hs, map_one]), map_one]
        map_mul' := by
          intro g h
          show f (s (g * h)) = f (s g) * f (s h)
          rw [← map_mul]
          exact hf _ _ (by rw [map_mul, hs, hs, hs]) }
    have hR : ∀ z d v, ρ (P.π (z, d)) v = (χ z : ℂ) • σ d v := by
      intro z d v
      show f (s (P.π (z, d))) v = _
      rw [hf _ (z, d) (hs _)]
      rfl
    refine ⟨ρ, ⟨?_, ?_, hR⟩, ?_⟩
    · intro v l
      refine ⟨1, fun _ => ⟨fun z => (χ z : ℂ), hχ⟩, fun _ => ⟨fun d => l (σ d v), hrat v l⟩, ?_⟩
      intro z d
      rw [hR, map_smul, Fin.sum_univ_one]
      rfl
    · refine ⟨hirr.1, fun W hW => hirr.2 W ?_⟩
      intro d v hv
      have := hW (P.π (1, d)) v hv
      rwa [hR, map_one, Units.val_one, one_smul] at this
    · intro ρ' ⟨_, _, hR'⟩
      ext g v
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      rw [hR, hR']
  · intro U _ _ _ ρ τ χ ψ σ δ hirr hR hT e
    have : Nontrivial V := hirr.1
    have hσ : ∀ d v, σ d v = ρ (P.π (1, d)) v := by
      intro d v; rw [hR, map_one, Units.val_one, one_smul]
    have hδ : ∀ d v, δ d v = τ (P.π (1, d)) v := by
      intro d v; rw [hT, map_one, Units.val_one, one_smul]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · ext z
        obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
        have := h (P.π (z, 1)) v0
        rw [hR, hT, map_one, map_one, Module.End.one_apply, Module.End.one_apply, map_smul] at this
        have hne : e v0 ≠ 0 := by simpa using hv0
        exact smul_left_injective ℂ hne this
      · intro d v
        rw [hσ, hδ, h]
    · rintro ⟨hχψ, h⟩ g v
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      rw [hR, hT, map_smul, h, hχψ]
