import OMAStatements.S_mo_49641

-- ID: mo-49641
-- UTC: 2026-12-22T23:00:25Z
-- SHA: fc3b2438cc881c1cfc2b3331ce4508be85faeb6f
-- Model: GPT-6
-- A holomorphic section suffices, even for an arbitrary Stein open set.
-- The strip hypotheses do not supply such a section directly. Descent
-- without a global section remains to be proved.

open Set OMA.S_mo_49641
open scoped Manifold ContDiff

theorem OMA.partial_1 (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (s : Set (ℂ × X))
    (hs : SteinOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ)) s)
    (g : X → ℂ) (hg : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ g)
    (inside : ∀ x, (g x, x) ∈ s) :
    (T2Space X → SteinOn 𝓘(ℂ, Fin n → ℂ) (univ : Set X)) ∧ T2Space X := by
  let i : X → ℂ × X := fun x => (g x, x)
  have hi : ContMDiff 𝓘(ℂ, Fin n → ℂ) (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ)) ∞ i :=
    hg.prodMk contMDiff_id
  have sub : univ ⊆ i ⁻¹' s := fun x _ => inside x
  have : T2Space s := hs.2.1
  have left : Function.LeftInverse (fun z : s => z.val.2) (s.codRestrict i inside) :=
    fun x => rfl
  have : T2Space X := (left.isEmbedding (continuous_subtype_val.snd)
    (hi.continuous.codRestrict inside)).t2Space
  refine ⟨fun _ => ⟨isOpen_univ, inferInstance, ?_, ?_⟩, inferInstance⟩
  · intro x _ y _ hxy
    obtain ⟨f, hf, h⟩ := hs.2.2.1 (i x) (inside x) (i y) (inside y)
      (fun he => hxy (congrArg Prod.snd he))
    exact ⟨f ∘ i, hf.comp hi.contMDiffOn sub, h⟩
  · intro K _ hK
    have hc := hs.2.2.2 (i '' K) (image_subset_iff.mpr (fun x _ => inside x))
      (hK.image hi.continuous)
    refine Eq.mp (congrArg IsCompact ?_) (hc.image continuous_snd)
    ext x
    constructor
    · rintro ⟨q, ⟨_, hq⟩, rfl⟩
      refine ⟨mem_univ _, fun f hf => ?_⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := hq (f ∘ Prod.snd)
        (hf.comp contMDiffOn_snd (fun _ _ => mem_univ _))
      exact ⟨y, hy, h⟩
    · rintro ⟨_, hx⟩
      refine ⟨i x, ⟨inside x, fun f hf => ?_⟩, rfl⟩
      obtain ⟨y, hy, h⟩ := hx (f ∘ i) (hf.comp hi.contMDiffOn sub)
      exact ⟨i y, mem_image_of_mem i hy, h⟩
