import OMAStatements.S_mo_397945
import Mathlib
-- mo-397945
-- UTC: 2026-12-26T14:31:46Z
-- SHA: 72beed9799d1c5cc08c3db0d646df601b44e3456
-- Model: GPT-6
-- A dense D of size at most F(X) would suffice. The general case remains open here.
open Cardinal Set Topology OMA.S_mo_397945
theorem OMA.partial_1 (X : Type) [TopologicalSpace X] [T3Space X] (D : Set X) :
    #(closure D : Set X) ≤ 2 ^ (#D * pseudocharacter X) := by
  classical
  let K := (pseudocharacter X).out
  let A (x : X) := {κ : Cardinal | ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ ⋂₀ U = {x} ∧ #U = κ}
  have fam (x : X) : ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ ⋂₀ U = {x} ∧ Nonempty (U ↪ K) := by
    have ne : (A x).Nonempty := by
      let V := {s : Set X | IsOpen s ∧ x ∈ s}
      refine ⟨#V, V, fun _ h => h.1, ?_, rfl⟩
      ext y
      rw [mem_sInter, mem_singleton_iff]
      constructor
      · intro h
        by_contra hn
        exact h {y}ᶜ ⟨isOpen_compl_singleton, by simp [Ne.symm hn]⟩ rfl
      · rintro rfl s hs
        exact hs.2
    obtain ⟨U, ho, hi, he⟩ := csInf_mem ne
    refine ⟨U, ho, hi, (Cardinal.le_def U K).mp ?_⟩
    rw [he, show #K = pseudocharacter X from mk_out _]
    exact le_ciSup (bddAbove_range (fun z => sInf (A z))) x
  choose U ho hi emb using fam
  let e (x : X) := (emb x).some
  have shrink (x : X) (s : U x) : ∃ t ∈ 𝓝 x, IsClosed t ∧ t ⊆ s.val := by
    apply exists_mem_nhds_isClosed_subset
    apply (ho x _ s.property).mem_nhds
    exact mem_sInter.mp (show x ∈ ⋂₀ U x by rw [hi]; simp) _ s.property
  choose t ht hc hs using shrink
  let code (x : closure D) : Set (D × K) :=
    {p | ∀ s : U x.val, e x.val s = p.2 → p.1.val ∈ t x.val s}
  have inj : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    have hy : y.val ∈ ⋂₀ U x.val := by
      apply mem_sInter.mpr
      intro u hu
      let s : U x.val := ⟨u, hu⟩
      apply hs x.val s
      by_contra hn
      have hyk : {z | ∀ w : U y.val, e y.val w = e x.val s → z ∈ t y.val w} ∈ 𝓝 y.val := by
        by_cases h : ∃ w, e y.val w = e x.val s
        · obtain ⟨w, hw⟩ := h
          apply Filter.mem_of_superset (ht y.val w)
          intro z hz a ha
          rwa [(e y.val).injective (ha.trans hw.symm)]
        · apply Filter.mem_of_superset Filter.univ_mem
          exact fun _ _ w hw => (h ⟨w,hw⟩).elim
      obtain ⟨v,hv,hov,hyv⟩ := mem_nhds_iff.mp hyk
      obtain ⟨z,⟨hz,hout⟩,hd⟩ := mem_closure_iff.mp y.property
        (v ∩ (t x.val s)ᶜ) (hov.inter (hc _ _).isOpen_compl) ⟨hyv,hn⟩
      have hcode : (⟨z,hd⟩,e x.val s) ∈ code x := by
        rw [he]
        exact hv hz
      exact hout (hcode s rfl)
    rw [hi] at hy
    exact (mem_singleton_iff.mp hy).symm
  simpa [mk_set, mk_prod, K] using mk_le_of_injective inj

