import OMAStatements.S_mo_284663
import Mathlib

-- Problem: mo-284663
-- Upstream: https://mathoverflow.net/questions/284663
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_284663
open OMA.S_mo_284663 Submodule
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
local instance dim : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
local instance paths : PathConnectedSpace SphereTwo :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (M := E) (by simp [E])) _ zero_le_one)

lemma pair (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [CompactSpace M] [ConnectedSpace M] (a b : M) (h : a ≠ b) :
    CompactConnectedPair n M :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨a,b,h⟩, contMDiff_snd, contMDiff_fst,
    contMDiff_id.prodMk contMDiff_id, contMDiff_snd.prodMk contMDiff_fst,
    contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)⟩

lemma circleNe : (1 : Circle) ≠ -1 := ne_neg_of_mem_unit_sphere ℝ (1 : Circle)

lemma circ : PairGraphIntersection 1 Circle 0 := by
  let p := PathConnectedSpace.somePath (1 : Circle) (-1)
  let f : C(Circle,Circle) := ⟨fun x => (-1) * x, by fun_prop⟩
  refine ⟨f, ∅, contMDiff_const.mul contMDiff_id, ?_, ?_, by simp, by simp⟩
  · exact ⟨⟨⟨fun z => p z.1 * z.2, by fun_prop⟩, by intro x; simp,
      by intro x; simp [f]⟩⟩
  · intro x
    simp [f]
    exact (ne_neg_of_mem_unit_sphere ℝ x).symm

def pole (i : Fin 3) : SphereTwo :=
  ⟨EuclideanSpace.single i 1, by simp⟩

def rot (a : SphereTwo) : C(SphereTwo,SphereTwo) :=
  ⟨fun x => ⟨(ℝ ∙ (a : E)).reflection (x : E), by
    simp [norm_eq_of_mem_sphere]⟩, by fun_prop⟩

lemma smooth (a : SphereTwo) : ContMDiff (𝓡 2) (𝓡 2) ∞ (rot a) := by
  exact ((ℝ ∙ (a : E)).reflection.contDiff.comp_contMDiff
    (contMDiff_coe_sphere (n := 2))).codRestrict_sphere (n := 2) (fun x => (rot a x).property)

lemma fixed (a x : SphereTwo) : rot a x = x ↔ x = a ∨ x = -a := by
  change (⟨_,_⟩ : SphereTwo) = x ↔ _
  rw [← Subtype.val_inj]
  change (ℝ ∙ (a : E)).reflection (x : E) = x.val ↔ _
  rw [reflection_eq_self_iff, mem_span_singleton]
  constructor
  · rintro ⟨c,h⟩
    have hc := congrArg norm h
    rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at hc
    rcases eq_or_eq_neg_of_abs_eq hc with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using h.symm))
    · exact Or.inr (Subtype.ext (by simpa using h.symm))
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, neg_one_smul ℝ _⟩

lemma formula (a x : SphereTwo) :
    (rot a x : E) = (2 : ℝ) • (inner ℝ (a : E) (x : E) • (a : E)) - (x : E) := by
  change (ℝ ∙ (a : E)).reflection (x : E) = _
  simp [reflection_singleton_apply, norm_eq_of_mem_sphere, two_smul]

lemma triple (x : SphereTwo) : rot (pole 1) (rot (pole 0) x) = rot (pole 2) x := by
  apply Subtype.ext
  rw [formula, formula, formula]
  ext i
  fin_cases i <;> simp [pole, EuclideanSpace.inner_single_left] <;> ring

lemma hom : (ContinuousMap.id SphereTwo).Homotopic (rot (pole 2)) := by
  let p := PathConnectedSpace.somePath (pole 0) (pole 1)
  refine ⟨⟨⟨fun z => rot (p z.1) (rot (pole 0) z.2), ?_⟩, ?_, ?_⟩⟩
  · apply continuous_induced_rng.2
    change Continuous (fun z : unitInterval × SphereTwo => (rot (p z.1) (rot (pole 0) z.2) : E))
    simp only [formula]
    fun_prop
  · intro x
    change rot (p 0) _ = x
    rw [p.source]
    exact Subtype.ext (reflection_reflection _ (x : E))
  · intro x
    change rot (p 1) _ = _
    rw [p.target]
    exact triple x

open Cardinal in
lemma card (X : Type) [TopologicalSpace X] [T35Space X] [ConnectedSpace X]
    (x y : X) (hne : x ≠ y) (hu : #X ≤ 𝔠) : #X = 𝔠 := by
  refine hu.antisymm (le_of_not_gt fun h => ?_)
  let := CompletelyRegularSpace.totallySeparatedSpace_of_cardinalMk_lt_continuum h
  exact hne (isPreconnected_univ.subsingleton (Set.mem_univ _) (Set.mem_univ _))

open Cardinal in
lemma same : Nonempty (SphereTwo ≃ Circle) := by
  apply Cardinal.eq.mp
  refine (card _ (pole 2) _ (ne_neg_of_mem_unit_sphere ℝ _) ?_).trans
    (card _ _ _ circleNe ?_).symm
  · refine (mk_subtype_le _).trans ?_
    change #E ≤ 𝔠
    refine (mk_le_of_injective (f := fun x : E => x.ofLp) (by intro a b h; exact congrArg (WithLp.toLp 2) h)).trans ?_
    rw [mk_arrow, lift_id, lift_id, mk_real]
    exact (power_le_power_left continuum_ne_zero mk_le_aleph0).trans_eq continuum_power_aleph0
  · exact (mk_subtype_le _).trans_eq mk_complex

abbrev V := EuclideanSpace ℝ (Fin 2)
def incD (x : SphereTwo) : V →L[ℝ] E :=
  mfderiv (𝓡 2) 𝓘(ℝ,E) (Subtype.val : SphereTwo → E) x

lemma chain (a x : SphereTwo) (v : V) :
    incD (rot a x) (mfderiv (𝓡 2) (𝓡 2) (rot a) x v) =
    (ℝ ∙ (a : E)).reflection (incD x v) := by
  let R := (ℝ ∙ (a : E)).reflection
  have hi := (contMDiff_coe_sphere (E := E) (n := 2) (m := ∞)).mdifferentiable (by simp)
  have h := mfderiv_comp x (hi (rot a x)) ((smooth a).mdifferentiable (by simp) x)
  have k := mfderiv_comp x (R.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) (hi x)
  rw [mfderiv_eq_fderiv, R.hasFDerivAt.fderiv] at k
  exact DFunLike.congr_fun (h.symm.trans k) v

lemma determinant (a x : SphereTwo) (hx : rot a x = x) :
    localDet (n := 2) (rot a) x = 4 := by
  have hs : ℝ ∙ (a : E) = ℝ ∙ (x : E) := by
    rcases (fixed a x).mp hx with rfl | rfl
    · rfl
    · change _ = ℝ ∙ (-(a : E))
      rw [← Set.neg_singleton, span_neg]
  let D : V →ₗ[ℝ] V := (mfderiv (𝓡 2) (𝓡 2) (rot a) x).toLinearMap
  have hd : D =
      -LinearMap.id := by
    apply LinearMap.ext
    intro v
    have hc := chain a x v
    rw [hx] at hc
    have hm : incD x v ∈ (ℝ ∙ (a : E))ᗮ := by
      rw [hs, ← range_mvfderiv_subtypeVal (n := 2) x]
      exact ⟨v,rfl⟩
    have hin : Function.Injective (incD x) := injective_mvfderiv_subtypeVal_sphere (n := 2) x
    apply hin
    change incD x (mfderiv (𝓡 2) (𝓡 2) (rot a) x v) = incD x (-v)
    exact hc.trans ((reflection_mem_subspace_orthogonalComplement_eq_neg hm).trans (map_neg (incD x) v).symm)
  unfold localDet
  suffices hh : LinearMap.det (D - LinearMap.id) = 4 from hh
  rw [hd, show -(LinearMap.id : V →ₗ[ℝ] V) - LinearMap.id = (-2 : ℝ) • LinearMap.id by
    rw [neg_smul, two_smul]; abel, LinearMap.det_smul, LinearMap.det_id]
  norm_num [V]

lemma sphere : PairGraphIntersection 2 SphereTwo 2 := by
  classical
  let a := pole 2
  refine ⟨rot a, {a,-a}, smooth a, hom, ?_, ?_, ?_⟩
  · intro x
    simp [fixed]
  · intro x hx
    rw [determinant a x ((fixed a x).mpr (by simpa using hx))]
    norm_num
  · have h₁ := determinant a a ((fixed a a).mpr (.inl rfl))
    have h₂ := determinant a (-a) ((fixed a (-a)).mpr (.inr rfl))
    norm_num [Finset.sum_insert, ne_neg_of_mem_unit_sphere ℝ a, h₁,h₂]

end
end OMA.Aux_mo_284663

open OMA.Aux_mo_284663 OMA.S_mo_284663

theorem OMA.solution : type_of% @OMA.S_mo_284663.main := by
  let := paths
  refine ⟨pair 2 SphereTwo (pole 0) _ (ne_neg_of_mem_unit_sphere ℝ _), sphere,
    pair 1 Circle _ _ circleNe, circ, ?_⟩
  rintro ⟨Q,h,h₂,h₀⟩
  have he := h _ _ same
  omega
