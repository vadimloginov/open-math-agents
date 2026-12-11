import OMAStatements.S_mo_184288
import Mathlib

-- Problem: mo-184288
-- Upstream: https://mathoverflow.net/questions/184288
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_184288

open OMA.S_mo_184288 (IsFiniteRankApprox)

private theorem smallProjection
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (ε : ℝ) (hZ : IsClosed (Z : Set (H × X)))
    (hε : ε < 1) (hsmall : ∀ z ∈ Z, ‖z.2‖ ≤ ε * ‖z‖) :
    ∃ P : (H × X) →L[ℂ] (H × X),
      (∀ w, P (P w) = P w) ∧ (∀ w, P w ∈ Z) ∧ (∀ z ∈ Z, P z = z) ∧
      (∀ w, ‖P w‖ ≤ ‖w‖) := by
  let f : Z →L[ℂ] H := (ContinuousLinearMap.fst ℂ H X).comp Z.subtypeL
  have hn (z : Z) : ‖z‖ = ‖f z‖ := by
    change ‖(z : H × X)‖ = ‖(z : H × X).1‖
    by_cases hz : (z : H × X) = 0
    · simp [hz]
    have hpos := norm_pos_iff.mpr hz
    have hs := (hsmall z z.property).trans_lt
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hε hpos)
    change max ‖(z : H × X).1‖ ‖(z : H × X).2‖ = ‖(z : H × X).1‖
    apply max_eq_left
    apply le_of_not_gt
    intro h
    change ‖(z : H × X).2‖ < max ‖(z : H × X).1‖ ‖(z : H × X).2‖ at hs
    exact (lt_irrefl _) ((max_eq_right h.le) ▸ hs)
  let : CompleteSpace Z := hZ.completeSpace_coe
  have ha : AntilipschitzWith 1 f := f.antilipschitz_of_bound fun z => by simp [hn z]
  have hc : IsClosed (f.range : Set H) := ha.isClosed_range f.uniformContinuous
  let : CompleteSpace f.range := hc.completeSpace_coe
  let e := f.equivRange ha.injective hc
  let P : (H × X) →L[ℂ] (H × X) := Z.subtypeL ∘L e.symm.toContinuousLinearMap ∘L
    f.range.orthogonalProjectionOnto ∘L ContinuousLinearMap.fst ℂ H X
  have hmem (w) : P w ∈ Z := Subtype.property _
  have hfix (z) (hz : z ∈ Z) : P z = z := by
    have he : (e ⟨z, hz⟩ : H) = z.1 := rfl
    change ((e.symm (f.range.orthogonalProjectionOnto z.1) : Z) : H × X) = z
    rw [← he, f.range.orthogonalProjectionOnto_mem_subspace_eq_self, e.symm_apply_apply]
  refine ⟨P, fun w => hfix _ (hmem w), hmem, hfix, fun w => ?_⟩
  let v := f.range.orthogonalProjectionOnto w.1
  change ‖e.symm v‖ ≤ ‖w‖
  rw [hn]
  have hv : f (e.symm v) = (v : H) := congrArg Subtype.val (e.apply_symm_apply v)
  rw [hv]
  exact (f.range.norm_orthogonalProjectionOnto_apply_le w.1).trans (le_max_left _ _)

private theorem finiteComplement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Submodule ℂ E) (hF : FiniteDimensional ℂ F) : OMA.S_mo_184288.IsComplemented F := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional F
  let P := F.subtypeL.comp p
  have hm (x) : P x ∈ F := Subtype.property _
  have hf (x) (hx : x ∈ F) : P x = x := congrArg Subtype.val (hp ⟨x, hx⟩)
  exact ⟨P, fun x => hf _ (hm x), hm, hf⟩

private theorem finiteExtension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z₁ Z₂ : Submodule ℂ E) (hZ₁ : OMA.S_mo_184288.IsComplemented Z₁) (hZ₂ : FiniteDimensional ℂ Z₂) :
    OMA.S_mo_184288.IsComplemented (Z₁ ⊔ Z₂) := by
  obtain ⟨P, _, hPmem, hPfix⟩ := hZ₁
  let R : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - P
  let F := Z₂.map R.toLinearMap
  have hF : FiniteDimensional ℂ F := inferInstance
  obtain ⟨Q, _, hQmem, hQfix⟩ := finiteComplement F hF
  let A := P + Q.comp R
  have hm (w) : A w ∈ Z₁ ⊔ Z₂ := by
    obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp (hQmem (R w))
    change R y = Q (R w) at heq
    change P w + Q (R w) ∈ Z₁ ⊔ Z₂
    have hRy : R y ∈ Z₁ ⊔ Z₂ :=
      (Z₁ ⊔ Z₂).sub_mem ((le_sup_right : Z₂ ≤ Z₁ ⊔ Z₂) hy) ((le_sup_left : Z₁ ≤ Z₁ ⊔ Z₂) (hPmem y))
    rw [← heq]
    exact (Z₁ ⊔ Z₂).add_mem ((le_sup_left : Z₁ ≤ Z₁ ⊔ Z₂) (hPmem w)) hRy
  have hf (z) (hz : z ∈ Z₁ ⊔ Z₂) : A z = z := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    have hxzero : R x = 0 := by
      change x - P x = 0
      rw [hPfix x hx, sub_self]
    have hyfix : Q (R y) = R y := hQfix _ (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)
    have hsum : P y + R y = y := by
      change P y + (y - P y) = y
      abel
    change P (x + y) + Q (R (x + y)) = x + y
    rw [map_add P, map_add R, hxzero, zero_add, hyfix, hPfix x hx, add_assoc, hsum]
  exact ⟨A, fun w => hf _ (hm w), hm, hf⟩

private theorem smallOnKernel
    {H₀ X : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : H₀ →L[ℂ] X) (ε : ℝ) (hT : IsFiniteRankApprox T) (hε : 0 < ε) :
    ∃ K₁ K₂ : Submodule ℂ H₀,
      IsClosed (K₁ : Set H₀) ∧ FiniteDimensional ℂ K₂ ∧ K₁ ⊔ K₂ = ⊤ ∧
      ∀ u ∈ K₁, ‖T u‖ ≤ ε * ‖u‖ := by
  obtain ⟨F, hF, hnear⟩ := hT ε hε
  let K := F.ker
  have hc : IsClosed (K : Set H₀) := F.isClosed_ker
  let : CompleteSpace K := hc.completeSpace_coe
  let L := Kᗮ
  have hcompl : IsCompl K L := K.isTopCompl_orthogonal.isCompl
  let g : L →ₗ[ℂ] F.range := F.toLinearMap.rangeRestrict.comp L.subtype
  have hg : Function.Injective g := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxK : (x : H₀) ∈ K := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hx0 : (x : H₀) = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint _ hxK x.property
    exact Subtype.ext hx0
  refine ⟨K, L, hc, FiniteDimensional.of_injective g hg, hcompl.sup_eq_top, fun u hu => ?_⟩
  simpa only [show F u = 0 from hu, sub_zero] using hnear u

private theorem hilbertianComplement
    {H H₀ X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (e : H₀ ≃L[ℂ] Z)
    (_hZ : IsClosed (Z : Set (H × X)))
    (hT : IsFiniteRankApprox
      ((ContinuousLinearMap.snd ℂ H X).comp (Z.subtypeL.comp e.toContinuousLinearMap))) :
    OMA.S_mo_184288.IsComplemented Z := by
  let g := Z.subtypeL.comp e.toContinuousLinearMap
  let T := (ContinuousLinearMap.snd ℂ H X).comp g
  let c : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₀ : ‖e.symm.toContinuousLinearMap‖ ≤ c := by dsimp [c]; linarith
  let ε : ℝ := 1 / (2 * c)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεc : ε * c = 1 / 2 := by dsimp [ε]; field_simp
  have hbound (u : H₀) : ‖u‖ ≤ c * ‖g u‖ := by
    calc
      ‖u‖ = ‖e.symm.toContinuousLinearMap (e u)‖ := by simp
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e u‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ c * ‖g u‖ := mul_le_mul_of_nonneg_right hc₀ (norm_nonneg _)
  obtain ⟨K₁, K₂, hK₁, hK₂, hsup, hsmall⟩ := smallOnKernel T ε hT hε
  let Z₁ := K₁.map g.toLinearMap
  let Z₂ := K₂.map g.toLinearMap
  let : CompleteSpace K₁ := hK₁.completeSpace_coe
  have hZ₁ : IsClosed (Z₁ : Set (H × X)) := by
    let f := g.comp K₁.subtypeL
    have ha : AntilipschitzWith ⟨c, hc.le⟩ f :=
      f.antilipschitz_of_bound fun u => hbound u
    have heq : (Z₁ : Set (H × X)) = Set.range f := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.property, rfl⟩
    rw [heq]
    exact ha.isClosed_range f.uniformContinuous
  have hZsmall (z : H × X) (hz : z ∈ Z₁) : ‖z.2‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
    change ‖T u‖ ≤ (1 / 2 : ℝ) * ‖g u‖
    calc
      ‖T u‖ ≤ ε * ‖u‖ := hsmall u hu
      _ ≤ ε * (c * ‖g u‖) := mul_le_mul_of_nonneg_left (hbound u) hε.le
      _ = (1 / 2 : ℝ) * ‖g u‖ := by rw [← mul_assoc, hεc]
  obtain ⟨P, hp, hm, hf, _⟩ := smallProjection Z₁ (1 / 2) hZ₁ (by norm_num) hZsmall
  have hsum : Z₁ ⊔ Z₂ = Z := by
    change K₁.map g.toLinearMap ⊔ K₂.map g.toLinearMap = Z
    rw [← Submodule.map_sup, hsup, Submodule.map_top]
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact (e u).property
    · intro z hz
      exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
  rw [← hsum]
  exact finiteExtension Z₁ Z₂ ⟨P, hp, hm, hf⟩ (inferInstance : FiniteDimensional ℂ Z₂)

end OMA.Aux_mo_184288

theorem OMA.solution : type_of% @OMA.S_mo_184288.main := by
  exact ⟨@OMA.Aux_mo_184288.smallProjection, @OMA.Aux_mo_184288.finiteComplement,
    @OMA.Aux_mo_184288.finiteExtension, @OMA.Aux_mo_184288.smallOnKernel,
    @OMA.Aux_mo_184288.hilbertianComplement⟩
