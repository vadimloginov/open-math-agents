import OMAStatements.S_mo_324473
import Mathlib

-- Problem: mo-324473
-- Upstream: https://mathoverflow.net/questions/324473
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_324473
open OMA.S_mo_324473 TensorProduct
variable {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

noncomputable def dualIso (v : B ⊗[R] A →ₗ[R] R) (c : R →ₗ[R] A ⊗[R] B)
    (h : IsDualPair R A B v c) : B ≃ₗ[R] (A →ₗ[R] R) :=
  LinearEquiv.ofBijective (TensorProduct.curry v) (by
    constructor
    · intro b d eq
      have aux (t : A ⊗[R] B) :
          (v.rTensor B) ((TensorProduct.assoc R B A B).symm (b ⊗ₜ[R] t)) =
          (v.rTensor B) ((TensorProduct.assoc R B A B).symm (d ⊗ₜ[R] t)) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add _ _ i j => simp [tmul_add, i, j]
        | tmul a y =>
          have E : v (b ⊗ₜ[R] a) = v (d ⊗ₜ[R] a) := LinearMap.congr_fun eq a
          simp [E]
      simpa using (show b = d from by
        have i := LinearMap.congr_fun h.1 b
        have j := LinearMap.congr_fun h.1 d
        simp at i j
        rw [← i, ← j, aux])
    · intro f
      refine ⟨TensorProduct.lid R B (f.rTensor B (c 1)), ?_⟩
      ext a
      have aux (t : A ⊗[R] B) :
          v ((TensorProduct.lid R B (f.rTensor B t)) ⊗ₜ[R] a) =
          f (TensorProduct.rid R A (v.lTensor A (TensorProduct.assoc R A B A (t ⊗ₜ[R] a)))) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add _ _ i j => simp [add_tmul, i, j]
        | tmul x y => simp [smul_tmul, mul_comm]
      have i := LinearMap.congr_fun h.2 a
      simp at i
      simp [aux, i])

variable {Γ : Type} [Ring Γ] [Algebra R Γ]

noncomputable def Q (χ : Γ →ₗ[R] Γ) (f : A →ₗ[R] R) : Γ ⊗[R] A →ₗ[R] Γ :=
  χ.comp ((TensorProduct.rid R Γ).toLinearMap.comp (f.lTensor Γ))

theorem equiv (ε : Γ →ₐ[R] R) (Δ : Γ →ₗ[R] Γ ⊗[R] Γ) (χ : Γ →ₗ[R] Γ)
    (ρ : A →ₗ[R] Γ ⊗[R] A) (ha : IsHopfAntipode R Γ ε Δ χ)
    (hc : IsComoduleCounit R Γ A ε ρ) (hs : IsComoduleCoassoc R Γ A Δ ρ)
    (f : A →ₗ[R] R) (x : A) :
    mulLin R Γ (((Q χ f).lTensor Γ) (ρ.lTensor Γ (ρ x))) = f x • (1 : Γ) := by
  rw [← hs x, LinearEquiv.coe_coe]
  have aux (t : Γ ⊗[R] A) :
      mulLin R Γ (((Q χ f).lTensor Γ) (TensorProduct.assoc R Γ Γ A (Δ.rTensor A t))) =
      f (TensorProduct.lid R A (ε.toLinearMap.rTensor A t)) • (1 : Γ) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add _ _ i j => simp [i, j, add_smul]
    | tmul g a =>
      have u (z : Γ ⊗[R] Γ) :
          (Q χ f).lTensor Γ (TensorProduct.assoc R Γ Γ A (z ⊗ₜ[R] a)) =
          f a • χ.lTensor Γ z := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add _ _ i j => simp [add_tmul, i, j, smul_add]
        | tmul b d => simp [Q, tmul_smul]
      simp [u, ha.1, smul_smul, mul_comm]
  rw [aux, hc x]

theorem first (ε : Γ →ₐ[R] R) (Δ : Γ →ₗ[R] Γ ⊗[R] Γ) (χ : Γ →ₗ[R] Γ)
    (ρ : A →ₗ[R] Γ ⊗[R] A) (k : ℕ) (e : Fin k → A) (φ : Fin k → (A →ₗ[R] R))
    (ha : IsHopfAntipode R Γ ε Δ χ)
    (hc : IsComoduleCounit R Γ A ε ρ) (hs : IsComoduleCoassoc R Γ A Δ ρ)
    (hb : IsDualBasis R A k e φ) :
    ∃ d : (A →ₗ[R] R) →ₗ[R] Γ ⊗[R] (A →ₗ[R] R),
      IsComoduleCounit R Γ (A →ₗ[R] R) ε d ∧ IsEvalEquivariant R Γ A ρ d ∧
      leftTriangle R A k e φ = LinearMap.id ∧ rightTriangle R A k e φ = LinearMap.id := by
  let d : (A →ₗ[R] R) →ₗ[R] Γ ⊗[R] (A →ₗ[R] R) :=
    { toFun := fun f => ∑ i, Q χ f (ρ (e i)) ⊗ₜ[R] φ i
      map_add' := by
        intro f g
        have u (t : Γ ⊗[R] A) : Q χ (f + g) t = Q χ f t + Q χ g t := by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add _ _ i j => simp [i, j, add_add_add_comm]
          | tmul a b => simp [Q]
        simp [u, add_tmul, Finset.sum_add_distrib]
      map_smul' := by
        intro r f
        have u (t : Γ ⊗[R] A) : Q χ (r • f) t = r • Q χ f t := by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add _ _ i j => simp [i, j, smul_add]
          | tmul a b => simp [Q]
        simp only [u, RingHom.id_apply]
        exact (map_sum (LinearMap.lsmul R (Γ ⊗[R] (A →ₗ[R] R)) r) (fun i => Q χ f (ρ (e i)) ⊗ₜ[R] φ i) Finset.univ).symm }
  have dual (f : A →ₗ[R] R) : ∑ i, f (e i) • φ i = f := by
    ext x
    simpa [LinearMap.sum_apply, mul_comm] using congrArg f (hb x)
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro f
    have u (t : Γ ⊗[R] A) : ε (Q χ f t) = f (TensorProduct.lid R A (ε.toLinearMap.rTensor A t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add _ _ i j => simp [i, j]
      | tmul a b => simp [Q, ha.2, mul_comm]
    simp [d, u, hc _, dual]
  · intro f x
    have u (t : Γ ⊗[R] A) : evalPairΓ R Γ A (d f) t =
        mulLin R Γ ((Q χ f).lTensor Γ (ρ.lTensor Γ t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add _ _ i j => simp [i, j]
      | tmul a b =>
        have w := congrArg (fun y => Algebra.lmul R Γ a (Q χ f (ρ y))) (hb b)
        simpa [d, evalPairΓ, evalPairAt, LinearMap.sum_apply, mulLin] using w
    rw [u, equiv ε Δ χ ρ ha hc hs]
  · ext f
    simp [leftTriangle, coevLin, tmul_sum, evalLin, dual]
  · ext x
    simp [rightTriangle, coevLin, sum_tmul, evalLin, hb _]

end OMA.Aux_mo_324473

open OMA.Aux_mo_324473

theorem OMA.solution : type_of% @OMA.S_mo_324473.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R Γ A _ _ _ _ _ ε Δ χ ρ k e φ
    exact first ε Δ χ ρ k e φ
  · intro R A B C _ _ _ _ _ _ _ v c w d h j
    exact ⟨(dualIso v c h).trans (dualIso w d j).symm⟩
  · intro M _ p hp h f
    ext x
    have e := congrArg f (h x)
    simp only [map_smul, map_zero, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by omega)
  · intro p hp
    refine ⟨LinearMap.id, ?_⟩
    intro h eq
    have e := LinearMap.congr_fun eq 1
    simp only [LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul] at e
    have u : (p : ℤ) ∣ 1 := ⟨h 1, e⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) u
    omega
