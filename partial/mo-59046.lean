import OMAStatements.S_mo_59046
import Mathlib

-- ID: mo-59046
-- UTC: 2026-12-26T16:09:43Z
-- SHA: 39aed66c4efdf5a6b528e0ae25a15c0d973fd20f
-- Model: GPT-6
-- A two-chart gluing along the flip is compact Hausdorff.
-- This leaves the existence or obstruction of the exotic smooth structure unresolved.

open OMA.S_mo_59046 Set Topology

theorem OMA.partial_1 {M X : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] [TopologicalSpace X] {D : Set M} (hd : IsCompact D)
    {f g : M → M} (hg : MapsTo g Dᶜ Dᶜ) (hi : LeftInvOn f g Dᶜ)
    (he : exchangesEnds D f) {i j : M → X} (li : IsOpenEmbedding i)
    (lj : IsOpenEmbedding j) (cover : ∀ z, z ∈ range i ∨ z ∈ range j)
    (glue : ∀ x y, i x = j y ↔ x ∈ Dᶜ ∧ f x = y) :
    CompactSpace X ∧ T2Space X := by
  obtain ⟨L, hL, hDL, _⟩ := exists_compact_between hd isOpen_univ (subset_univ D)
  obtain ⟨C, hC, hc⟩ := he.1 _ isOpen_interior hDL
  have split (z : X) : z ∈ range i ∨ z ∈ j '' D := by
    rcases cover z with h | ⟨y, rfl⟩
    · exact Or.inl h
    by_cases hy : y ∈ D
    · exact Or.inr ⟨y, hy, rfl⟩
    exact Or.inl ⟨g y, (glue _ _).mpr ⟨hg hy, hi hy⟩⟩
  constructor
  · have eq : i '' (C ∪ D) ∪ j '' L = univ := by
      apply eq_univ_of_forall
      intro z
      rcases split z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
      · by_cases hx : x ∈ C ∪ D
        · exact Or.inl ⟨x, hx, rfl⟩
        obtain ⟨a,b⟩ := not_or.mp hx
        exact Or.inr ⟨f x, interior_subset (hc x a b), ((glue _ _).mpr ⟨b,rfl⟩).symm⟩
      · exact Or.inr ⟨y, interior_subset (hDL hy), rfl⟩
    exact ⟨eq ▸ (((hC.union hd).image li.continuous).union (hL.image lj.continuous))⟩
  · let sep (x y : X) := ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v
    have same {k : M → X} (hk : IsOpenEmbedding k) (x y : M) (h : k x ≠ k y) :
        sep (k x) (k y) := by
      obtain ⟨u,v,hu,hv,hx,hy,hdis⟩ := t2_separation (fun e : x = y => h (congrArg k e))
      exact ⟨_,_,hk.isOpenMap u hu,hk.isOpenMap v hv,mem_image_of_mem k hx,
        mem_image_of_mem k hy,disjoint_image_of_injective hk.injective hdis⟩
    have cross (x y : M) (hy : y ∈ D) (hne : i x ≠ j y) : sep (i x) (j y) := by
      by_cases hx : x ∈ D
      · obtain ⟨U,hu,hdu,hout⟩ := he.2 L hL
        refine ⟨_,_,li.isOpenMap U hu,lj.isOpenMap _ isOpen_interior,
          mem_image_of_mem i (hdu hx),mem_image_of_mem j (hDL hy),?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
        obtain ⟨had,rfl⟩ := (glue a b).mp hba.symm
        exact hout a ⟨ha,had⟩ (interior_subset hb)
      · rw [(glue x (f x)).mpr ⟨hx,rfl⟩] at hne ⊢
        exact same lj _ _ hne
    constructor
    intro x y hne
    rcases split x with ⟨a,rfl⟩ | ⟨a,ha,rfl⟩ <;> rcases split y with ⟨b,rfl⟩ | ⟨b,hb,rfl⟩
    · exact same li a b hne
    · exact cross a b hb hne
    · obtain ⟨u,v,hu,hv,hx,hy,hdis⟩ := cross b a ha (Ne.symm hne)
      exact ⟨v,u,hv,hu,hy,hx,hdis.symm⟩
    · exact same lj a b hne

