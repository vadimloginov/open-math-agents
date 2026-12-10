import OMAStatements.S_mo_431140
import Mathlib

-- Problem: mo-431140
-- Upstream: https://mathoverflow.net/questions/431140
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_431140

open OMA.S_mo_431140
open Module

section Common

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

noncomputable def onePower : TensorPower R 1 M ≃ₗ[R] M :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

noncomputable def oneRef : ReflexiveTensorPower R M 1 ≃ₗ[R] Dual R (Dual R M) :=
  (onePower R M).dualMap.dualMap

theorem tensorProjective [Module.Finite R M] [Module.Projective R M] (p : ℕ) :
    Module.Projective R (TensorPower R p M) := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let : Module.Free R (TensorPower R p (Fin n → R)) :=
    Module.Free.of_basis (Basis.piTensorProduct (fun _ : Fin p =>
      Module.Free.chooseBasis R (Fin n → R)))
  exact Module.Projective.of_split
    (PiTensorProduct.map (fun _ : Fin p => g))
    (PiTensorProduct.map (fun _ : Fin p => f))
    (by rw [← PiTensorProduct.map_comp]; simp [hfg, PiTensorProduct.map_id])

noncomputable def flatten (p q : ℕ) :
    TensorPower R q (TensorPower R p M) ≃ₗ[R] TensorPower R (p * q) M := by
  induction q with
  | zero =>
    exact (TensorPower.algebraMap₀ (R := R) (M := TensorPower R p M)).symm.trans
      ((TensorPower.algebraMap₀ (R := R) (M := M)).trans
        (TensorPower.cast R M (Nat.mul_zero p).symm))
  | succ q ih =>
    exact (TensorPower.mulEquiv (R := R) (M := TensorPower R p M) (n := q) (m := 1)).symm.trans
      ((TensorProduct.congr ih (onePower R (TensorPower R p M))).trans
        ((TensorPower.mulEquiv (R := R) (M := M)).trans
          (TensorPower.cast R M (Nat.mul_succ p q).symm)))

theorem projectiveCase [Module.Finite R M] [Module.Projective R M] (p q : ℕ) :
    Nonempty (ReflexiveTensorPower R (ReflexiveTensorPower R M p) q ≃ₗ[R]
      ReflexiveTensorPower R M (p * q)) := by
  let : Module.Finite R (TensorPower R p M) := by
    change Module.Finite R (PiTensorProduct R (fun _ : Fin p => M))
    infer_instance
  let := tensorProjective R M p
  let e := (Module.evalEquiv R (TensorPower R p M)).symm
  exact ⟨((PiTensorProduct.congr (fun _ : Fin q => e)).trans
    (flatten R M p q)).dualMap.dualMap⟩

end Common

section PID

variable (R M : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

noncomputable def pidPower (p : ℕ) :
    ReflexiveTensorPower R M p ≃ₗ[R]
      ReflexiveTensorPower R (M ⧸ Submodule.torsion R M) p := by
  classical
  let T := Submodule.torsion R M
  let f : M →ₗ[R] M ⧸ T := T.mkQ
  letI : Module.Free R (M ⧸ T) := by
    dsimp [T]
    infer_instance
  have hex := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr T.mkQ_surjective)
  let g := Classical.choose hex
  have hfg : f.comp g = LinearMap.id := Classical.choose_spec hex
  let F : TensorPower R p M →ₗ[R] TensorPower R p (M ⧸ T) :=
    PiTensorProduct.map (fun _ : Fin p => f)
  let G : TensorPower R p (M ⧸ T) →ₗ[R] TensorPower R p M :=
    PiTensorProduct.map (fun _ : Fin p => g)
  have hFG : F.comp G = LinearMap.id := by
    dsimp [F, G]
    rw [← PiTensorProduct.map_comp]
    simp [hfg, PiTensorProduct.map_id]
  have hGF : F.dualMap.comp G.dualMap = LinearMap.id := by
    apply LinearMap.ext
    intro φ
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change φ (G (F (PiTensorProduct.tprod R x))) = φ (PiTensorProduct.tprod R x)
    simp only [F, G, PiTensorProduct.map_tprod]
    have ht (i : Fin p) : g (f (x i)) - x i ∈ T := by
      apply (Submodule.Quotient.mk_eq_zero T).mp
      change f (g (f (x i)) - x i) = 0
      rw [map_sub]
      have h := DFunLike.congr_fun hfg (f (x i))
      change f (g (f (x i))) = f (x i) at h
      rw [h, sub_self]
    choose c hc using fun i => (Submodule.mem_torsion_iff _).mp (ht i)
    let a : Fin p → R := fun i => c i
    have ha (i : Fin p) : a i ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (c i).property
    have heq : (fun i => a i • g (f (x i))) = (fun i => a i • x i) := by
      funext i
      have h : a i • (g (f (x i)) - x i) = 0 := hc i
      rwa [smul_sub, sub_eq_zero] at h
    have hmul := congrArg (PiTensorProduct.tprod R) heq
    rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ] at hmul
    have hφ := congrArg (fun z => φ z) hmul
    simp only [map_smul, smul_eq_mul] at hφ
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)) hφ
  exact (LinearEquiv.ofLinearMap F.dualMap G.dualMap hGF
    (by rw [LinearMap.dualMap_comp_dualMap, hFG, LinearMap.dualMap_id])).dualMap

end PID

theorem pidCase : part3_pid_fg_module_reflexive_power_mul := by
  intro R M _ _ _ _ _ _ p q
  let Q := M ⧸ Submodule.torsion R M
  let : Module.Free R Q := by dsimp [Q]; infer_instance
  obtain ⟨e⟩ := projectiveCase R Q p q
  exact ⟨((PiTensorProduct.congr (fun _ : Fin q => pidPower R M p)).dualMap.dualMap.trans
    e).trans (pidPower R M (p * q)).symm⟩

theorem infiniteCase : part4_infinite_dim_counterexample := by
  let K := ZMod 2
  let V := ℕ →₀ K
  let DD := Dual K (Dual K V)
  have h₀ : Cardinal.aleph0 ≤ Module.rank K V := by
    simp [V]
  have h₁ := rank_lt_rank_dual h₀
  have h₂ := rank_lt_rank_dual (h₀.trans h₁.le)
  have h₃ := rank_lt_rank_dual (h₀.trans (h₁.le.trans h₂.le))
  have h₄ := rank_lt_rank_dual (h₀.trans (h₁.le.trans (h₂.le.trans h₃.le)))
  rintro ⟨e⟩
  let e₁ : ReflexiveTensorPower K V 1 ≃ₗ[K] DD := oneRef K V
  let e₂ : ReflexiveTensorPower K (ReflexiveTensorPower K V 1) 1 ≃ₗ[K]
      Dual K (Dual K DD) :=
    (oneRef K (ReflexiveTensorPower K V 1)).trans e₁.dualMap.dualMap
  have eqr := (e₂.symm.trans (e.trans e₁)).rank_eq
  exact (h₃.trans h₄).ne eqr.symm

end OMA.Aux_mo_431140

theorem OMA.solution : type_of% @OMA.S_mo_431140.main := by
  refine ⟨?_, ?_, OMA.Aux_mo_431140.pidCase, OMA.Aux_mo_431140.infiniteCase⟩
  · intro R M _ _ _
    ext f x
    rfl
  · intro R M _ _ _ _ _ p q
    exact OMA.Aux_mo_431140.projectiveCase R M p q
