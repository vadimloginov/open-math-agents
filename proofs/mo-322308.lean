import OMAStatements.S_mo_322308
import Mathlib

-- Problem: mo-322308
-- Upstream: https://mathoverflow.net/questions/322308
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold ContDiff
open Set


namespace OMA.Aux_mo_322308
open OMA.S_mo_322308

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {c : Bool} (F : SmoothEndAction V W c)

lemma product (a b : End V) (h : IsUnit a ∨ IsUnit b) :
    action F (a * b) = action F a * action F b := by
  cases c <;> simp [action, Ring.inverse_mul h, F.map_mul]

variable [FiniteDimensional ℝ V]

lemma smoothAt (a : (End V)ˣ) : ContDiffAt ℝ ∞ (action F) (a : End V) := by
  have := FiniteDimensional.complete ℝ V
  cases c
  · exact F.smooth.contDiffAt
  · exact F.smooth.contDiffAt.comp _ (contDiffAt_ringInverse ℝ a)

lemma sign :
    fderiv ℝ (action F) 1 = if c then -fderiv ℝ F.map 1 else fderiv ℝ F.map 1 := by
  have := FiniteDimensional.complete ℝ V
  cases c
  · rfl
  · change fderiv ℝ (F.map ∘ Ring.inverse) (1 : End V) = -fderiv ℝ F.map 1
    have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (End V)ˣ)
    rw [Units.val_one] at hi
    rw [fderiv_comp _ (F.smooth.differentiable (by simp) _)
      hi.differentiableAt, hi.fderiv]
    apply ContinuousLinearMap.ext
    intro x
    simp

lemma intertwine (a : (End V)ˣ) (A : End V →L[ℝ] End V) (B : End W →L[ℝ] End W)
    (ha : A 1 = (a : End V)) (h : ∀ x, action F (A x) = B (action F x)) (x : End V) :
    fderiv ℝ (action F) (a : End V) (A x) = B (fderiv ℝ (action F) 1 x) := by
  have hd : DifferentiableAt ℝ (action F) (A 1) := by
    rw [ha]
    exact (smoothAt F a).differentiableAt (by simp)
  have he : action F ∘ A = B ∘ action F := funext h
  have e := congrArg (fun f => fderiv ℝ f (1 : End V)) he
  rw [fderiv_comp _ hd A.differentiableAt, fderiv_comp (1 : End V) B.differentiableAt
    ((smoothAt F 1).differentiableAt (by simp)), A.fderiv, B.fderiv, ha] at e
  exact DFunLike.congr_fun e x

lemma gauge (a : (End V)ˣ) (x y z : End V) (h : x * (a : End V) + z = (a : End V) * y) :
    fderiv ℝ (action F) 1 x * action F a + fderiv ℝ (action F) (a : End V) z =
      action F a * fderiv ℝ (action F) 1 y := by
  have e := congrArg (fderiv ℝ (action F) (a : End V)) h
  rw [map_add] at e
  have er := intertwine F a ((ContinuousLinearMap.mul ℝ (End V)).flip a)
    ((ContinuousLinearMap.mul ℝ (End W)).flip (action F a)) (one_mul _)
    (fun t => product F t a (.inr a.isUnit)) x
  have el := intertwine F a (ContinuousLinearMap.mul ℝ (End V) a)
    (ContinuousLinearMap.mul ℝ (End W) (action F a)) (mul_one _)
    (fun t => product F a t (.inl a.isUnit)) y
  exact (congrArg (· + fderiv ℝ (action F) (a : End V) z) er.symm).trans (e.trans el)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

lemma chain (f : M → End V) (x : M) (hu : IsUnit (f x))
    (hf : ContMDiffAt I 𝓘(ℝ, End V) ∞ f x) :
    dToEnd I (action F ∘ f) x = (fderiv ℝ (action F) (f x)).comp (dToEnd I f x) := by
  have hs : ContDiffAt ℝ ∞ (action F) (f x) := smoothAt F hu.unit
  unfold dToEnd
  rw [mfderiv_comp x (hs.contMDiffAt.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

end OMA.Aux_mo_322308

open OMA.S_mo_322308 OMA.Aux_mo_322308
theorem OMA.solution : type_of% @OMA.S_mo_322308.main := by
  intro V W _ _ _ _ E H M _ _ _ I _ _ _ _ _ _ ι K L G _ _ _ _ J _ _ _ _ c F U g form A C
  let ψ : (End V)ˣ →* End W :=
    { toFun := fun a => action F a
      map_one' := by cases c <;> simp [action, F.map_one]
      map_mul' := fun a b => product F a b (.inl a.isUnit) }
  let φ := ψ.toHomUnits
  let D := fderiv ℝ (action F) 1
  refine ⟨φ, D, fun i x => D.comp (form i x), fun _ => rfl, rfl, sign F,
    ⟨A.openSet, A.cover, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun _ _ _ => rfl, ?_⟩
  · intro i j x hx
    exact (smoothAt F (g i j x)).contMDiffAt.comp_contMDiffWithinAt
      (f := transition g i j) x (A.smooth i j x hx)
  · intro i x hx
    rw [A.ident i x hx, map_one]
  · intro i j k x hi hj hk
    rw [← map_mul, A.cocycle i j k x hi hj hk]
  · intro i p hp
    exact (D.contMDiff _).comp_contMDiffWithinAt
      (f := fun q : TangentBundle I M => form i q.proj q.2) p (C.smooth i p hp)
  · intro i j x hi hj v
    have hs := (A.smooth i j).contMDiffAt
      (((A.openSet i).inter (A.openSet j)).mem_nhds (show x ∈ U i ∩ U j from ⟨hi, hj⟩))
    change D (form i x v) * action F (g i j x) +
      dToEnd I (action F ∘ transition g i j) x v = action F (g i j x) * D (form j x v)
    rw [chain F I _ x (g i j x).isUnit hs]
    exact gauge F (g i j x) _ _ _ (C.gauge i j x hi hj v)
  · intro ρ hρ
    let f := fun z => (ρ z : End V)
    constructor
    · intro z
      exact (smoothAt F (ρ z)).contMDiffAt.comp (f := f) z (hρ z)
    · have e := chain F J f 1 (ρ 1).isUnit (hρ 1)
      have h : f 1 = 1 := by simp [f]
      rw [h] at e
      exact e
