import OMAStatements.S_mo_330501
import Mathlib

-- ID: mo-330501
-- UTC: 2026-12-25T20:05:41Z
-- SHA: 82f38815c37a674003173ec42a45d8365bdc8872
-- Model: GPT-6
-- A topological subdivision is equivalent to a surjective monotone map
-- of faces respecting point supports, finite over every principal ideal.
-- It remains to construct two such maps for a non-PL pair on a manifold,
-- or prove that their existence forces a common linear subdivision.
open OMA.S_mo_330501

theorem OMA.partial_1 {V : Type} (K : AbstractSimplicialComplex V)
    (s : Finset V) (hs : s ∈ K.faces) :
    ∃ x : Realization K, x.coords.support = s := by
  classical
  have hp : (0 : ℝ) < s.card := by exact_mod_cast (K.isRelLowerSet_faces hs).1.card_pos
  let w : StdSimplex s := ⟨fun _ => (s.card : ℝ)⁻¹, fun _ => by positivity, by
    simp [hp.ne']⟩
  refine ⟨simplexInclusion K s hs w, ?_⟩
  ext i
  rw [Finsupp.mem_support_iff]
  simp [simplexInclusion, w, hp.ne']

theorem OMA.partial_2 {M V W : Type} [TopologicalSpace M]
    (K : AbstractSimplicialComplex V) (hK : Realization K ≃ₜ M)
    (L : AbstractSimplicialComplex W) (hL : Realization L ≃ₜ M) :
    IsSubdivision K hK L hL ↔
      ∃ c : Finset W → Finset V, Set.MapsTo c L.faces K.faces ∧
        Set.SurjOn c L.faces K.faces ∧ MonotoneOn c L.faces ∧
        (∀ s ∈ K.faces, {t ∈ L.faces | c t ⊆ s}.Finite) ∧
        ∀ x : Realization L, c x.coords.support = (hK.symm (hL x)).coords.support := by
  classical
  let f := hL.trans hK.symm
  have memK (x : Realization L) (s : Finset V) :
      hL x ∈ hK '' closedSimplex K s ↔ (f x).coords.support ⊆ s := by
    constructor
    · rintro ⟨y, hy, he⟩
      change (hK.symm (hL x)).coords.support ⊆ s
      rw [← he, hK.symm_apply_apply]
      exact hy
    · exact fun h => ⟨hK.symm (hL x), h, hK.apply_symm_apply _⟩
  constructor
  · intro sub
    have mono (x y : Realization L) (h : x.coords.support ⊆ y.coords.support) :
        (f x).coords.support ⊆ (f y).coords.support := by
      obtain ⟨S, _, e⟩ := sub.2 _ (f y).support_mem
      have hy := (memK y _).mpr (Finset.Subset.refl (f y).coords.support)
      rw [e] at hy
      obtain ⟨t, ht, z, hz, he⟩ := Set.mem_iUnion₂.mp hy
      have : z = y := hL.injective he
      subst z
      apply (memK x _).mp
      rw [e]
      exact Set.mem_iUnion₂.mpr ⟨t, ht, x, Finset.Subset.trans h hz, rfl⟩
    choose b hb using fun t : L.faces => OMA.partial_1 L t.val t.property
    let c := fun t : Finset W => if h : t ∈ L.faces then
      (f (b ⟨t,h⟩)).coords.support else ∅
    have eq (x : Realization L) : c x.coords.support = (f x).coords.support := by
      dsimp only [c]
      rw [dif_pos x.support_mem]
      exact Finset.Subset.antisymm (mono _ _ (hb ⟨_, x.support_mem⟩).le) (mono _ _ (hb ⟨_, x.support_mem⟩).ge)
    refine ⟨c, ?_, ?_, ?_, ?_, eq⟩
    · intro t ht
      simp only [c, dif_pos ht]
      exact (f _).support_mem
    · intro s hs
      obtain ⟨x, hx⟩ := OMA.partial_1 K s hs
      refine ⟨_, (f.symm x).support_mem, ?_⟩
      rw [eq, f.apply_symm_apply, hx]
    · intro t ht u hu h
      obtain ⟨x, rfl⟩ := OMA.partial_1 L t ht
      obtain ⟨y, rfl⟩ := OMA.partial_1 L u hu
      rw [eq, eq]
      exact mono _ _ h
    · intro s hs
      obtain ⟨S, _, e⟩ := sub.2 s hs
      refine (S.biUnion Finset.powerset).finite_toSet.subset ?_
      rintro t ⟨ht, hc⟩
      obtain ⟨x, rfl⟩ := OMA.partial_1 L t ht
      rw [eq, ← memK, e] at hc
      obtain ⟨u, hu, y, hy, he⟩ := Set.mem_iUnion₂.mp hc
      have : y = x := hL.injective he
      subst y
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_powerset.mpr hy⟩
  · rintro ⟨c, maps, _, mono, fin, eq⟩
    constructor
    · intro t ht
      refine ⟨c t, maps ht, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      apply (memK x _).mpr
      change (hK.symm (hL x)).coords.support ⊆ _
      rw [← eq]
      exact mono x.support_mem ht hx
    · intro s hs
      refine ⟨(fin s hs).toFinset, fun t ht => ((fin s hs).mem_toFinset.mp ht).1, ?_⟩
      ext z
      obtain ⟨x, rfl⟩ := hL.surjective z
      rw [memK, Set.mem_iUnion₂]
      change (hK.symm (hL x)).coords.support ⊆ s ↔ _
      rw [← eq]
      constructor
      · intro hx
        exact ⟨_, (fin s hs).mem_toFinset.mpr ⟨x.support_mem, hx⟩, x, Finset.Subset.refl _, rfl⟩
      · rintro ⟨t, ht, y, hy, he⟩
        have : y = x := hL.injective he
        subst y
        obtain ⟨ht', hc⟩ := (fin s hs).mem_toFinset.mp ht
        exact Finset.Subset.trans (mono x.support_mem ht' hy) hc

