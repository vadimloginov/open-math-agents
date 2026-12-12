import OMAStatements.S_mo_489655
import Mathlib

-- Problem: mo-489655
-- Upstream: https://mathoverflow.net/questions/489655
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_489655
open OMA.S_mo_489655

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma onVertical {K : E × E →ₗ[ℝ] E}
    (hk : K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E))
    (y : E) : K (0, y) = y :=
  LinearMap.congr_fun hk (y, 0)

lemma complement {K : E × E →ₗ[ℝ] E}
    (hk : K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E)) :
    IsCompl (LinearMap.ker K) (verticalSubspace E) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro ⟨a,b⟩ h1 h2
    change a = 0 at h2
    subst a
    change K (0,b) = 0 at h1
    rw [onVertical hk] at h1
    subst b
    rfl
  · rw [codisjoint_iff_le_sup]
    intro p _
    refine Submodule.mem_sup.mpr ⟨p - (0,K p), ?_, (0,K p), rfl, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, onVertical hk, sub_self]

lemma connection (H : Submodule ℝ (E × E)) (h : IsCompl H (verticalSubspace E)) :
    ∃! K : E × E →ₗ[ℝ] E,
      K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) ∧
      LinearMap.ker K = H := by
  let P := (verticalSubspace E).projection H h.symm
  have hp (p : E × E) : (P p).1 = 0 := Submodule.projection_apply_mem h.symm p
  have he (p : E × E) : (0, (P p).2) = P p := Prod.ext (hp p).symm rfl
  refine ⟨(LinearMap.snd ℝ E E).comp P, ⟨?_, ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro p
    change (P (0, p.1)).2 = p.1
    have e : P (0,p.1) = (0,p.1) :=
      Submodule.projection_apply_left h.symm ⟨(0,p.1), rfl⟩
    rw [e]
  · ext p
    change (P p).2 = 0 ↔ p ∈ H
    constructor
    · intro hz
      have e : P p = 0 := Prod.ext (hp p) hz
      have hs : p - P p ∈ H := Submodule.sub_projection_mem h.symm p
      rwa [e, sub_zero] at hs
    · intro hm
      have e : P p = 0 := Submodule.projection_apply_right h.symm ⟨p, hm⟩
      rw [e]
      rfl
  · rintro K ⟨hk, hker⟩
    apply LinearMap.ext
    intro p
    have hs : p - P p ∈ H := Submodule.sub_projection_mem h.symm p
    rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero] at hs
    change K p = (P p).2
    exact hs.trans ((congrArg K (he p).symm).trans (onVertical hk _))

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {X Y Z : E → E} {x : E}

lemma dv (hX : DifferentiableAt ℝ X x) (v : E) (w : E × E) :
    fderiv ℝ (vertLift X) (x,v) w = (0, fderiv ℝ X x w.1) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : E) (x,v)).prodMk
    (hX.hasFDerivAt.comp (f := Prod.fst) (x,v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,v))))
  exact congrArg (fun L : E × E →L[ℝ] E × E => L w) h.fderiv

lemma dh (hg : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) (v : E) (w : E × E) :
    fderiv ℝ (horizLift Γ X) (x,v) w =
      (fderiv ℝ X x w.1, -(Γ x (X x) w.2 + (Γ x (fderiv ℝ X x w.1) v +
        fderiv ℝ Γ x w.1 (X x) v))) := by
  have a := hX.hasFDerivAt.comp (f := Prod.fst) (x,v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,v)))
  have b := hg.hasFDerivAt.comp (g := Γ) (f := Prod.fst) (x,v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,v)))
  have h := a.prodMk (((b.clm_apply a).clm_apply hasFDerivAt_snd).neg)
  exact congrArg (fun L : E × E →L[ℝ] E × E => L w) h.fderiv

lemma dc (hg : DifferentiableAt ℝ Γ x) (hY : DifferentiableAt ℝ Y x)
    (hz : ContDiffAt ℝ 2 Z x) (u : E) :
    fderiv ℝ (covDeriv Γ Y Z) x u =
      fderiv ℝ Z x (fderiv ℝ Y x u) + fderiv ℝ (fderiv ℝ Z) x u (Y x) +
      (Γ x (Y x) (fderiv ℝ Z x u) + (Γ x (fderiv ℝ Y x u) (Z x) +
        fderiv ℝ Γ x u (Y x) (Z x))) := by
  have d := (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (d.hasFDerivAt.clm_apply hY.hasFDerivAt).add
    ((hg.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply
      (hz.differentiableAt (by norm_num)).hasFDerivAt)
  exact congrArg (fun L : E →L[ℝ] E => L u) h.fderiv

lemma mixed {γ : ℝ × ℝ → E} (h : ContDiffAt ℝ 2 γ (0,0)) :
    fderiv ℝ (partialS γ) (0,0) (0,1) = fderiv ℝ (partialT γ) (0,0) (1,0) := by
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e (u w : ℝ × ℝ) :
      fderiv ℝ (fun p => fderiv ℝ γ p u) (0,0) w =
        fderiv ℝ (fderiv ℝ γ) (0,0) w u := by
    rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const u (0,0))).fderiv]
    simp
  unfold partialS partialT
  rw [e, e]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

lemma curvature (hg : DifferentiableAt ℝ Γ x) (hx : DifferentiableAt ℝ X x)
    (hy : DifferentiableAt ℝ Y x) (hz : ContDiffAt ℝ 2 Z x) :
    dombrowskiK Γ (x, Z x) (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)) =
        -riemannCurv Γ X Y Z x := by
  unfold lieBracket riemannCurv
  rw [dh hg hy, dh hg hx]
  have a := dc hg hy hz (X x)
  have b := dc hg hx hz (Y x)
  unfold covDeriv at a b ⊢
  rw [a, b, (hz.isSymmSndFDerivAt (by simp)).eq (X x) (Y x)]
  simp [dombrowskiK, horizLift, lieBracket]
  abel

lemma splitBracket (p W : E × E) (A B : E → E)
    (h : tauPush E W = A p.1) (k : dombrowskiK Γ p W = -B p.1) :
    W = horizLift Γ A p - vertLift B p := by
  change W.1 = A p.1 at h
  change W.2 + Γ p.1 W.1 p.2 = -B p.1 at k
  apply Prod.ext
  · simpa [horizLift, vertLift] using h
  · change W.2 = -Γ p.1 (A p.1) p.2 - B p.1
    rw [← h, eq_sub_iff_add_eq.mpr k]
    abel

end OMA.Aux_mo_489655

open OMA.S_mo_489655 OMA.Aux_mo_489655 in
theorem OMA.solution : type_of% @OMA.S_mo_489655.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _
    refine ⟨?_, ?_, ?_, fun _ hk => complement hk, connection⟩
    · apply ContinuousLinearMap.ext
      intro p
      rfl
    · ext p
      change (∃ q : E × E, ((0 : E), q.1) = p) ↔ p.1 = 0
      constructor
      · rintro ⟨q, rfl⟩
        rfl
      · intro hp
        exact ⟨(p.2,0), Prod.ext hp.symm rfl⟩
    · ext p
      change ((0 : E), p.1) = (0 : E × E) ↔ p.1 = 0
      simp
  · intro E _ _ Γ X p W
    refine ⟨?_, rfl, ?_, rfl, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro q
      simp [dombrowskiK, almostTangentJ, tauPush]
    · simp [dombrowskiK, vertLift]
    · simp [dombrowskiK, horizLift]
    · apply Prod.ext
      · simp [horizLift, vertLift, tauPush]
      · simp [horizLift, vertLift, tauPush, dombrowskiK]
  · intro E _ _ Γ γ hγ hs
    rw [mixed hγ, hs]
    rfl
  · intro E _ _ Γ X Y Z x v hg hx hy hz hv
    subst v
    have hc := curvature hg hx hy hz
    have ht : tauPush E (lieBracket (horizLift Γ X) (horizLift Γ Y) (x,Z x)) =
        lieBracket X Y x := by
      unfold lieBracket
      rw [dh hg hy, dh hg hx]
      rfl
    refine ⟨?_, ht, ?_, hc, splitBracket _ _ _ _ ht hc⟩
    · unfold lieBracket
      rw [dv hy, dv hx]
      simp [vertLift]
    · unfold lieBracket
      rw [dv hy, dh hg hx]
      simp [vertLift, horizLift, covDeriv]
