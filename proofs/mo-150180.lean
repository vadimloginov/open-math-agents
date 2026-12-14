import OMAStatements.S_mo_150180
import Mathlib

-- Problem: mo-150180
-- Upstream: https://mathoverflow.net/questions/150180
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_150180
open OMA.S_mo_150180
variable {N : ℕ}

lemma base (x : Enhanced N) : x.curve.periods ≤ x.liftedPeriods := by
  intro z hz
  change (↑z : Point x.curve) ∈ x.level
  rw [(QuotientAddGroup.eq_zero_iff z).mpr hz]
  exact x.level.zero_mem

lemma disc (h : 0 < N) (x : Enhanced N) : DiscreteTopology x.liftedPeriods := by
  have hm (z : x.liftedPeriods) : (N : ℂ) * z.val ∈ x.curve.periods := by
    let w : x.level := ⟨QuotientAddGroup.mk' x.curve.periods z.val, z.property⟩
    have hw : N • w = 0 := by
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_natCard w).trans (dvd_of_eq x.order))
    rw [← nsmul_eq_mul, ← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' x.curve.periods (N • z.val) = 0
    rw [map_nsmul]
    exact congrArg Subtype.val hw
  let F : x.liftedPeriods → x.curve.periods := fun z => ⟨N * z.val, hm z⟩
  have hc : Continuous F := (continuous_const.mul continuous_subtype_val).subtype_mk hm
  have hi : Function.Injective F := by
    intro z w he
    exact Subtype.ext (mul_left_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast h.ne')
      (congrArg Subtype.val he))
  let := x.curve.discrete
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro z
  have he : F ⁻¹' {F z} = {z} := Set.ext fun _ => hi.eq_iff
  rw [← he]
  exact (isOpen_discrete _).preimage hc

noncomputable def target (h : 0 < N) (x : Enhanced N) : PeriodLattice where
  periods := x.liftedPeriods
  discrete := disc h x
  spans := top_unique (x.curve.spans ▸ Submodule.span_mono (base x))

lemma oneScale (z : ℂ) : scale 1 z = z := one_mul z

lemma maps (h : 0 < N) (x : Enhanced N) :
    x.curve.periods ≤ (target h x).periods.comap (scale 1) := by
  intro z hz
  change scale 1 z ∈ x.liftedPeriods
  rw [oneScale]
  exact base x hz

lemma kernel (h : 0 < N) (x : Enhanced N) :
    (pointMap (L := x.curve) (M := target h x) 1 (maps h x)).ker = x.level := by
  ext p
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective x.curve.periods p
  change (↑(scale 1 z) : Point (target h x)) = 0 ↔ z ∈ x.liftedPeriods
  rw [QuotientAddGroup.eq_zero_iff, oneScale]
  rfl

noncomputable def build (h : 0 < N) (x : Enhanced N) : CyclicIsogeny N where
  source := x.curve
  target := target h x
  scalar := 1
  maps_periods := maps h x
  cyclic := by rw [kernel]; exact x.cyclic
  degree := by rw [kernel]; exact x.order

lemma recover (h : 0 < N) (x : Enhanced N) : (build h x).enhanced = x := by
  have hk := kernel h x
  cases x
  unfold CyclicIsogeny.enhanced build
  rw [Enhanced.mk.injEq]
  exact ⟨rfl, heq_of_eq hk⟩

lemma lifted (f : CyclicIsogeny N) (z : ℂ) :
    z ∈ f.enhanced.liftedPeriods ↔ scale f.scalar z ∈ f.target.periods :=
  QuotientAddGroup.eq_zero_iff _

lemma comp (a b : ℂˣ) (z : ℂ) : scale a (scale b z) = scale (a * b) z :=
  (mul_assoc _ _ _).symm

lemma forward (f g : CyclicIsogeny N) (e : IsogenyIso f g) :
    EnhancedIso f.enhanced g.enhanced := by
  obtain ⟨a,b,ha,hb,he⟩ := e
  refine ⟨a,ha,fun z => ?_⟩
  rw [lifted, lifted, comp, ← he, ← comp]
  exact hb _

lemma backward (f g : CyclicIsogeny N) (e : EnhancedIso f.enhanced g.enhanced) :
    IsogenyIso f g := by
  obtain ⟨a,ha,hb⟩ := e
  refine ⟨a, g.scalar * a * f.scalar⁻¹, ha, fun z => ?_, by group⟩
  specialize hb (scale f.scalar⁻¹ z)
  rw [lifted, lifted, comp, comp, comp, mul_inv_cancel, oneScale] at hb
  exact hb

end OMA.Aux_mo_150180

open OMA.S_mo_150180 OMA.Aux_mo_150180 in
theorem OMA.solution : type_of% @OMA.S_mo_150180.main := by
  intro N h
  let e : Quot (@IsogenyIso N) ≃ Quot (@EnhancedIso N) :=
    { toFun := Quot.lift (fun f => Quot.mk _ f.enhanced)
        (fun f g r => Quot.sound (forward f g r))
      invFun := Quot.lift (fun x => Quot.mk _ (build h x)) (by
        intro x y r
        apply Quot.sound
        apply backward
        rwa [recover, recover])
      left_inv := by
        intro q
        induction q using Quot.inductionOn with
        | _ f =>
          apply Quot.sound
          apply backward
          rw [recover]
          exact ⟨1, fun z => by rw [oneScale], fun z => by rw [oneScale]⟩
      right_inv := by
        intro q
        induction q using Quot.inductionOn with
        | _ x =>
          change Quot.mk (@EnhancedIso N) (build h x).enhanced = Quot.mk _ x
          rw [recover] }
  exact ⟨e, fun _ => rfl, fun x => ⟨build h x, rfl, rfl, rfl, rfl⟩⟩
