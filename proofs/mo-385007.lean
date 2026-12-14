import OMAStatements.S_mo_385007
import Mathlib

-- Problem: mo-385007
-- Upstream: https://mathoverflow.net/questions/385007
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_385007
open OMA.S_mo_385007 Bundle
open scoped Manifold ContDiff Bundle Topology

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [TopologicalSpace Y]
  {H K : Type} [TopologicalSpace H] [TopologicalSpace K]
  [ChartedSpace H X] [ChartedSpace K Y]
  {I : ModelWithCorners ℂ E H} {J : ModelWithCorners ℂ F K}
  [IsManifold I 1 X] [IsManifold J 1 Y]

lemma along {f : X → Y} (hf : ContMDiff I J ∞ f)
    (b : ∀ x, TangentSpace J (f x) →L[ℂ] ℂ)
    (hb : ContMDiff I (cotModel J) ∞ (fun x ↦ (⟨f x, b x⟩ : Cotangent J Y))) :
    HolomorphicOne I (fun x ↦ (b x).comp (mfderiv I J f x)) := by
  intro x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  have h := (contMDiffAt_hom_bundle _).1 (hb x)
  have d := (hf x).mfderiv_const (m := ∞) (by simp)
  apply (h.2.clm_comp d).congr_of_eventuallyEq
  have hyx := (trivializationAt F (TangentSpace J) (f x)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))
  filter_upwards [hf.continuous.continuousAt hyx] with y hy
  change f y ∈ (trivializationAt F (TangentSpace J) (f x)).baseSet at hy
  ext v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, id_eq, Trivialization.symmL_continuousLinearMapAt _ hy]
  rfl

lemma hpull {f : X → Y} (hf : ContMDiff I J ∞ f)
    {a : OneForm (X := Y) J} (ha : HolomorphicOne J a) :
    HolomorphicOne I (pull I J f a) :=
  along hf (fun x ↦ a (f x)) (ContMDiff.comp ha hf)

lemma hadd {a b : OneForm (X := X) I} (ha : HolomorphicOne I a)
    (hb : HolomorphicOne I b) : HolomorphicOne I (fun x ↦ a x + b x) := by
  intro x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  have h := ((contMDiffAt_hom_bundle _).1 (ha x)).2.add
    ((contMDiffAt_hom_bundle _).1 (hb x)).2
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  ext v
  simp [ContinuousLinearMap.inCoordinates]

lemma dz : HolomorphicOne (X := ℂ) 𝓘(ℂ, ℂ) (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) := by
  intro x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ∞ (fun _ : ℂ ↦ ContinuousLinearMap.id ℂ ℂ) x := contMDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  ext
  simp [ContinuousLinearMap.inCoordinates]
  rfl

lemma taut [IsManifold (cotModel I) 1 (Cotangent I X)] :
    HolomorphicOne (cotModel I) (tautological (X := X) I) :=
  along (X := Cotangent I X) (Y := X) (I := cotModel I) (J := I) (f := (TotalSpace.proj : Cotangent I X → X)) (contMDiff_proj _) (fun p ↦ p.2) contMDiff_id

lemma necessary {a : OneForm (X := Y) J} (ha : HolomorphicOne J a)
    {w : Form (X := X) I 2} (h : Realizes I J w a) : Exact I w := by
  obtain ⟨f,hf,_,_,he⟩ := h
  exact ⟨_, hpull hf ha, he⟩

omit [IsManifold I 1 X] [IsManifold J 1 Y] in
lemma retract {f : X → Y} {r : Y → X} (hf : ContMDiff I J ∞ f)
    (hr : ContMDiff J I ∞ r) (h : r ∘ f = id) (x : X) :
    Function.LeftInverse (mfderiv J I r (f x)) (mfderiv I J f x) := by
  intro v
  have e := mfderiv_comp x (hr.mdifferentiable (by simp) (f x))
    (hf.mdifferentiable (by simp) x)
  have he : mfderiv I I (r ∘ f) x = ContinuousLinearMap.id ℂ E := by
    rw [h, mfderiv_id]
    rfl
  rw [e] at he
  exact DFunLike.congr_fun he v

lemma graph {i : X → Y} {r : Y → X} (hi : ContMDiff I J ∞ i)
    (hr : ContMDiff J I ∞ r) (h : r ∘ i = id)
    {w : Form (X := X) I 2} (hw : Exact I w) :
    Realizes I (cotModel J) w (tautological (X := Y) J) := by
  obtain ⟨a,ha,ha'⟩ := hw
  let s : Y → Cotangent J Y := fun y ↦ ⟨y, pull J I r a y⟩
  have hs : ContMDiff J (cotModel J) ∞ s := hpull hr ha
  have hp : ContMDiff (cotModel J) J ∞ (TotalSpace.proj : Cotangent J Y → Y) :=
    contMDiff_proj _
  have hf := hs.comp hi
  have hg := hr.comp hp
  have hl : Function.LeftInverse (r ∘ TotalSpace.proj) (s ∘ i) := congrFun h
  refine ⟨_, hf, hl.isEmbedding hg.continuous hf.continuous,
    fun x ↦ (retract (Y := Cotangent J Y) (J := cotModel J) hf hg h x).injective, ?_⟩
  suffices pull I (cotModel J) (s ∘ i) (tautological J) = a by rw [this, ha']
  funext x
  ext v
  have e := mfderiv_comp (s (i x)) (hr.mdifferentiable (by simp) (i x))
    (hp.mdifferentiable (by simp) (s (i x)))
  have l := retract (Y := Cotangent J Y) (J := cotModel J) hf hg h x v
  erw [e] at l
  have hx : r (i x) = x := congrFun h x
  exact congrArg (fun (t : X × E) ↦ a t.1 t.2)
    (Prod.ext hx l : (r (i x), _) = (x, v))

omit [IsManifold I 1 X] [IsManifold J 1 Y] in
lemma liftZero {a : OneForm (X := Y) J} {w : Form (X := X) I 2}
    (h : Realizes I J w a) :
    Realizes I (J.prod 𝓘(ℂ, ℂ)) w (fun q : Y × ℂ ↦
      pull (J.prod 𝓘(ℂ, ℂ)) J Prod.fst a q +
      pull (J.prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) Prod.snd
        (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) q) := by
  obtain ⟨f,hf,he,hd,hw⟩ := h
  let j : Y → Y × ℂ := fun y ↦ (y,0)
  have hj : ContMDiff J (J.prod 𝓘(ℂ, ℂ)) ∞ j := contMDiff_id.prodMk contMDiff_const
  have hp : ContMDiff (J.prod 𝓘(ℂ, ℂ)) J ∞ (@Prod.fst Y ℂ) := contMDiff_fst
  have hq : ContMDiff (J.prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ∞ (@Prod.snd Y ℂ) := contMDiff_snd
  have hl : Function.LeftInverse Prod.fst j := fun _ ↦ rfl
  have hg := hj.comp hf
  refine ⟨_, hg, (hl.isEmbedding hp.continuous hj.continuous).comp he, ?_, ?_⟩
  · intro x
    rw [mfderiv_comp x (hj.mdifferentiable (by simp) (f x)) (hf.mdifferentiable (by simp) x)]
    exact (retract hj hp rfl (f x)).injective.comp (hd x)
  · refine Eq.trans (congrArg (dOne I) ?_) hw
    funext x
    ext v
    have ep := mfderiv_comp x (hp.mdifferentiable (by simp) ((j ∘ f) x))
      (hg.mdifferentiable (by simp) x)
    have eq := mfderiv_comp x (hq.mdifferentiable (by simp) ((j ∘ f) x))
      (hg.mdifferentiable (by simp) x)
    change mfderiv I J f x = _ at ep
    change mfderiv I 𝓘(ℂ, ℂ) (fun _ : X ↦ (0 : ℂ)) x = _ at eq
    rw [mfderiv_const] at eq
    rw [show pull I J f a x = (a (f x)).comp (mfderiv I J f x) from rfl, ep]
    exact (congrArg (fun z : ℂ ↦ a (f x) ((mfderiv (J.prod 𝓘(ℂ, ℂ)) J Prod.fst ((j ∘ f) x)) (mfderiv I (J.prod 𝓘(ℂ, ℂ)) (j ∘ f) x v)) + z) (DFunLike.congr_fun eq v).symm).trans (add_zero _)

lemma both [IsManifold (cotModel J) 1 (Cotangent J Y)]
    {i : X → Y} {r : Y → X} (hi : ContMDiff I J ∞ i)
    (hr : ContMDiff J I ∞ r) (h : r ∘ i = id) (w : Form (X := X) I 2) :
    (Exact I w ↔ Realizes I (cotModel J) w (tautological (X := Y) J)) ∧
    (Exact I w ↔ Realizes I (contactModel J) w (normalizedContact (X := Y) J)) := by
  have ht := taut (I := J) (X := Y)
  have hc : HolomorphicOne (contactModel J) (normalizedContact (X := Y) J) :=
    hadd (hpull contMDiff_fst ht) (hpull contMDiff_snd dz)
  exact ⟨⟨graph hi hr h, necessary ht⟩,
    ⟨fun hw ↦ liftZero (graph hi hr h hw), necessary hc⟩⟩

end OMA.Aux_mo_385007

open OMA.Aux_mo_385007 OMA.S_mo_385007
open scoped Manifold ContDiff Bundle

theorem OMA.solution : type_of% @OMA.S_mo_385007.main := by
  intro n W _ _ _ _ _ w _
  constructor
  · intro k
    exact both (i := fun x : W ↦ (x, (0 : Space k))) (r := Prod.fst)
      (contMDiff_id.prodMk contMDiff_const) contMDiff_fst rfl w
  · intro E _ _ _ Y _ _ _ _ _ a ha
    exact necessary ha
