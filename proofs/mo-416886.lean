import OMAStatements.S_mo_416886
import Mathlib

-- Problem: mo-416886
-- Upstream: https://mathoverflow.net/questions/416886
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_416886

theorem OMA.solution : type_of% @OMA.S_mo_416886.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ K V _
    let f : G × V → (G ⧸ K) × V := fun p => (QuotientGroup.mk p.1, p.1 • p.2)
    have h : ∀ p q, (assocSetoid G K V).r p q ↔ f p = f q := by
      rintro ⟨g,v⟩ ⟨a,w⟩
      change (∃ k : K, g * (k : G) = a ∧ (k⁻¹ : G) • v = w) ↔
        ((g : G ⧸ K), g • v) = ((a : G ⧸ K), a • w)
      rw [Prod.mk.injEq, QuotientGroup.eq]
      constructor
      · rintro ⟨k, rfl, rfl⟩
        simp [mul_smul]
      · rintro ⟨hk, he⟩
        refine ⟨⟨g⁻¹ * a, hk⟩, by simp, ?_⟩
        change (g⁻¹ * a)⁻¹ • v = w
        rw [mul_inv_rev, inv_inv, mul_smul, he, inv_smul_smul]
    let F : AssocBundle G K V → (G ⧸ K) × V :=
      Quotient.lift f (fun p q => (h p q).mp)
    have hi : Function.Injective F := by
      intro x y
      induction x using Quotient.inductionOn with
      | _ p =>
        induction y using Quotient.inductionOn with
        | _ q => exact fun e => Quotient.sound ((h p q).mpr e)
    have hs : Function.Surjective F := by
      rintro ⟨x,v⟩
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      refine ⟨Quotient.mk _ (g, g⁻¹ • v), ?_⟩
      change (_, g • g⁻¹ • v) = _
      rw [smul_inv_smul]
    exact ⟨Equiv.ofBijective F ⟨hi,hs⟩, fun _ _ => rfl⟩
  · intro A _ _ g X U V
    have d (Z : A) : HasDerivAt (fun t : ℝ => t • Z) Z 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const Z
    have u := (hasDerivAt_const (0 : ℝ) (1 : A)).add (d U)
    have v := (hasDerivAt_const (0 : ℝ) X).add (d V)
    have w := (hasDerivAt_const (0 : ℝ) (1 : A)).sub (d U)
    convert (((u.const_mul (g : A)).mul v).mul w).mul_const ((g⁻¹ : Aˣ) : A) using 1
    · rfl
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    noncomm_ring
  · intro L _ _ K E X
    let B : L →ₗ[ℝ] L :=
      { toFun := fun z => ⁅z, X⁆
        map_add' := fun a b => add_lie a b X
        map_smul' := fun t a => smul_lie t a X }
    let P := LinearMap.fst ℝ L L
    let Q := LinearMap.snd ℝ L L
    refine ⟨(K.mkQ.comp P).prod (E.toLinearMap.comp (B.comp P + Q)), fun _ _ => rfl, ?_, ?_⟩
    · rintro ⟨x,y⟩
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective K x
      refine ⟨(z, E.symm y - ⁅z,X⁆), ?_⟩
      change (_, E (⁅z,X⁆ + (E.symm y - ⁅z,X⁆))) = _
      rw [add_sub_cancel, E.apply_symm_apply]
      rfl
    · intro a b
      change ((Submodule.Quotient.mk a : L ⧸ K), E (⁅a,X⁆ + b)) = (0,0) ↔ _
      rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero, EmbeddingLike.map_eq_zero_iff,
        add_comm, add_eq_zero_iff_eq_neg]
