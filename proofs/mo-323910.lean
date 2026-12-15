import OMAStatements.S_mo_323910
import Mathlib

-- Problem: mo-323910
-- Upstream: https://mathoverflow.net/questions/323910
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set
open scoped NNReal Topology
open OMA.S_mo_323910

namespace OMA.Aux_mo_323910

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {n : ℕ}

lemma glue : Gluing X := by
  classical
  intro ι U ho hc s hs
  have h (x : X) : ∃ i, x ∈ U i := mem_iUnion.mp (hc.symm ▸ mem_univ x : x ∈ ⋃ i, U i)
  choose j hj using h
  let f := fun x => (s (j x)).val ⟨x, hj x⟩
  have he (i) (x : U i) : f x = (s i).val x := hs _ i x _ x.property
  have hf : LocallyLipschitz f := by
    intro x
    let y : U (j x) := ⟨x, hj x⟩
    obtain ⟨K,t,ht,hK⟩ := (show LocallyLipschitz (s (j x)).val from (s (j x)).property) y
    refine ⟨K, Subtype.val '' t, ?_, ?_⟩
    · change _ ∈ 𝓝 y.val
      rw [← (ho _).isOpenEmbedding_subtypeVal.map_nhds_eq]
      exact Filter.image_mem_map ht
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      rw [he, he]
      exact hK ha hb
  refine ⟨⟨f,hf⟩, he, fun g hg => Subtype.ext (funext fun x => ?_)⟩
  exact hg (j x) ⟨x,hj x⟩

noncomputable def constHom (X : Type) [MetricSpace X] : ℝ →+* L X where
  toFun r := ⟨fun _ => r, LocallyLipschitz.const _⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma zeroPoint (χ : L X →+* ℝ) (a : L X) (ha : χ a = 0) : ∃ x, a.val x = 0 := by
  by_contra! h
  have hl : LocallyLipschitz a.val := a.property
  have hi : LocallyLipschitz (fun x => (a.val x)⁻¹) := by
    intro x
    have hd : ContDiffAt ℝ 1 (fun t : ℝ => t⁻¹) (a.val x) :=
      contDiffAt_id.inv (h x)
    obtain ⟨K,t,ht,hK⟩ := hd.exists_lipschitzOnWith
    obtain ⟨J,u,hu,hJ⟩ := hl x
    refine ⟨K*J, u ∩ a.val ⁻¹' t, Filter.inter_mem hu (hl.continuous.continuousAt ht), ?_⟩
    exact hK.comp (hJ.mono inter_subset_left) inter_subset_right
  let b : L X := ⟨_,hi⟩
  have hab : a * b = 1 := Subtype.ext (funext fun x => mul_inv_cancel₀ (h x))
  have := congrArg χ hab
  simp [ha] at this

lemma common {ι : Type} [Fintype ι] (χ : L X →+* ℝ) (a : ι → L X) :
    ∃ x, ∀ i, (a i).val x = χ (a i) := by
  let b := fun i => a i - constHom X (χ (a i))
  have hb (i) : χ (b i) = 0 := by
    unfold b
    rw [map_sub, show χ (constHom X (χ (a i))) = χ (a i) from
      Real.ringHom_apply (χ.comp (constHom X)) _, sub_self]
  obtain ⟨x,hx⟩ := zeroPoint χ (∑ i, b i ^ 2) (by simp [hb])
  change ev x (∑ i, b i ^ 2) = 0 at hx
  rw [map_sum] at hx
  simp only [map_pow] at hx
  refine ⟨x, fun i => sub_eq_zero.mp ?_⟩
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (ev x (b j)))).mp hx i
    (Finset.mem_univ _)
  exact (sq_eq_zero_iff.mp ht)

noncomputable def coord (S : Set (Plane n)) (i : Fin n) : L ↥S :=
  ⟨fun x => x.val i, (show LipschitzWith 1 (fun x : S => x.val i) from by
    intro x y
    simpa using! edist_le_pi_edist x.val y.val i).locallyLipschitz⟩

lemma character {S : Set (Plane n)} (χ : L ↥S →+* ℝ) : ∃ x : S, χ = ev x := by
  obtain ⟨x,hx⟩ := common χ (coord S)
  refine ⟨x, ?_⟩
  apply RingHom.ext
  intro a
  obtain ⟨y,hy⟩ := common χ (fun j : Option (Fin n) => j.elim a (coord S))
  have e : y = x := Subtype.ext (funext fun i => (hy (some i)).trans (hx i).symm)
  subst y
  exact (hy none).symm

lemma reconstruct {S : Set (Plane n)} (φ : L ↥S →+* L X) :
    ∃! f : X → S, LocallyLipschitz f ∧
      ∀ (a : L ↥S) (x : X), (φ a).val x = a.val (f x) := by
  choose f hf using fun x : X => character ((ev x).comp φ)
  have he (a : L ↥S) (x : X) : (φ a).val x = a.val (f x) :=
    DFunLike.congr_fun (hf x) a
  refine ⟨f, ⟨?_,he⟩, ?_⟩
  · intro x
    have hl (i : Fin n) : LocallyLipschitz (fun y => (f y).val i) := by
      have e : (φ (coord S i)).val = fun y => (f y).val i := funext (he _)
      rw [← e]
      exact (φ _).property
    choose K t ht hK using fun i => hl i x
    refine ⟨Finset.univ.sup K, ⋂ i, t i, Filter.iInter_mem.mpr ht, ?_⟩
    intro y hy z hz
    change edist (f y).val (f z).val ≤ _
    apply edist_pi_le_iff.mpr
    intro i
    exact (hK i (mem_iInter.mp hy i) (mem_iInter.mp hz i)).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) _)
  · rintro g ⟨_,hg⟩
    exact funext fun x => Subtype.ext (funext fun i =>
      (hg (coord S i) x).symm.trans (he _ x))

noncomputable def pull {f : X → Y} (hf : LocallyLipschitz f) : L Y →+* L X where
  toFun a := ⟨a.val ∘ f, (show LocallyLipschitz a.val from a.property).comp hf⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma criterion (S : Set (Plane n)) (m : ℕ) (E : Set S) :
    Parametrized m S E ↔ CharacterTest m S E := by
  classical
  constructor
  · rintro ⟨ι,hι,D,f,hf,hcov⟩
    refine ⟨ι,hι,D,fun i => pull (hf i).choose_spec.locallyLipschitz, ?_⟩
    intro χ hχ
    obtain ⟨x,rfl⟩ := character χ
    obtain ⟨i,z,rfl⟩ := hcov x (fun hx => hχ x hx rfl)
    exact ⟨i,ev z,rfl⟩
  rintro ⟨ι,hι,D,φ,hφ⟩
  choose f hf using fun i => (reconstruct (φ i)).exists
  choose K U hu hk using fun i x => (hf i).1 x
  choose T ht hc using fun i => countable_cover_nhds (hu i)
  let (i : ι) : Countable ↥(T i) := (ht i).to_subtype
  let J := Σ i, ↥(T i)
  let A (j : J) : Set (Plane m) := {z | ∃ h : z ∈ D j.1, (⟨z,h⟩ : D j.1) ∈ U j.1 j.2.val}
  let g (j : J) (z : A j) : D j.1 := ⟨z.val, z.property.choose⟩
  refine ⟨J, inferInstance, A, fun j z => f j.1 (g j z), ?_, ?_⟩
  · intro j
    refine ⟨K j.1 j.2.val, ?_⟩
    intro a b
    have hg (z : A j) : g j z ∈ U j.1 j.2.val := z.property.choose_spec
    exact hk j.1 j.2.val (hg a) (hg b)
  · intro x hx
    have he (y : S) (hy : y ∈ E) : ev x ≠ ev y := by
      intro e
      have ex : x = y := Subtype.ext (funext fun i => DFunLike.congr_fun e (coord S i))
      exact hx (ex.symm ▸ hy)
    obtain ⟨i,ψ,hψ⟩ := hφ (ev x) he
    obtain ⟨z,rfl⟩ := character ψ
    obtain ⟨w,hw,hz⟩ := mem_iUnion₂.mp (show z ∈ ⋃ w ∈ T i, U i w by rw [hc]; trivial)
    refine ⟨⟨i,w,hw⟩, ⟨z.val,z.property,hz⟩, ?_⟩
    change f i z = x
    exact Subtype.ext (funext fun k =>
      ((hf i).2 (coord S k) z).symm.trans (DFunLike.congr_fun hψ (coord S k)))

end OMA.Aux_mo_323910

open OMA.Aux_mo_323910

theorem OMA.solution : type_of% @OMA.S_mo_323910.main := by
  exact ⟨fun _ _ => glue, fun _ S => ⟨fun _ _ φ => reconstruct φ, criterion S⟩⟩
