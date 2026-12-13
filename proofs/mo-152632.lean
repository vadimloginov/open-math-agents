import OMAStatements.S_mo_152632
import Mathlib

-- Problem: mo-152632
-- Upstream: https://mathoverflow.net/questions/152632
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_152632
open OMA.S_mo_152632 Filter TopologicalSpace Topology

variable {X G : Type} [TopologicalSpace X] [CommSemiring G]
  {μ : Clopens X → G}

lemma addSup (hμ : IsClopenMeasure μ) {J : Type} (s : Finset J)
    (A : J → Clopens X) (hd : (s : Set J).PairwiseDisjoint A) :
    μ (s.sup A) = ∑ j ∈ s, μ (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.1
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, hμ.2, ih]
    · intro i hi j hj hij
      exact hd (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    · exact Finset.disjoint_sup_right.mpr fun j hj =>
        hd (by simp) (by simp [hj]) (by rintro rfl; contradiction)

lemma stable (hμ : IsClopenMeasure μ) {R : Type} [CommSemiring R] [Finite R]
    [TopologicalSpace R] [DiscreteTopology R] (φ : G →+* R)
    (f : X → G) (hf : Continuous (φ ∘ f)) :
    ∃ r : R, ∃ P : ClopenPartition X, ∀ Q ≤ P, ∀ t : Tags Q,
      φ (taggedSum μ f t) = r := by
  classical
  let := Fintype.ofFinite R
  let A : R → Clopens X := fun r => ⟨(φ ∘ f) ⁻¹' {r}, (isClopen_discrete _).preimage hf⟩
  have hd : ∀ {r s}, r ≠ s → Disjoint (A r) (A s) := by
    intro r s hrs
    apply Clopens.coe_disjoint.mp
    exact Set.disjoint_left.mpr fun x (hx : φ (f x) = r) (hy : φ (f x) = s) =>
      hrs (hx.symm.trans hy)
  let D := Finset.univ.image A
  have hi : D.SupIndep id := by
    apply Finset.supIndep_iff_pairwiseDisjoint.mpr
    intro a ha b hb hab
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
    exact hd (fun h => hab (congrArg A h))
  have hs : D.sup id = ⊤ := by
    apply top_unique
    intro x _
    exact (show A (φ (f x)) ≤ D.sup id from
      Finset.le_sup (f := id) (Finset.mem_image_of_mem A (Finset.mem_univ _))) (show x ∈ A (φ (f x)) from rfl)
  refine ⟨∑ r, φ (μ (A r)) * r, Finpartition.ofErase D hi hs, ?_⟩
  intro Q hQ t
  have split (r : R) : μ (A r) = ∑ C : Q.parts, μ (A r ⊓ C.val) := by
    have e : Q.parts.sup (fun C => A r ⊓ C) = A r := by
      simpa using Q.sup_parts_apply (f := fun C => A r ⊓ C)
        (fun _ _ => inf_sup_left _ _ _) (by simp)
    conv_lhs => rw [← e]
    rw [addSup hμ Q.parts (fun C => A r ⊓ C) (fun _ ha _ hb hab =>
      (Q.disjoint ha hb hab).mono inf_le_right inf_le_right)]
    exact (Finset.sum_attach Q.parts (fun C => μ (A r ⊓ C))).symm
  unfold taggedSum
  rw [map_sum]
  simp_rw [split, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := R))]
  refine Finset.sum_congr rfl ?_
  intro C _
  obtain ⟨B, hB, hCB⟩ := hQ C.property
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hB).2
  have ht : φ (f (t C).val) = r := hCB (t C).property
  rw [Finset.sum_eq_single r, map_mul, ht, inf_eq_right.mpr hCB]
  · intro s _ hsr
    rw [((hd hsr).mono_right hCB).eq_bot, hμ.1, map_zero, zero_mul]
  · simp

end OMA.Aux_mo_152632

open OMA.S_mo_152632 OMA.Aux_mo_152632 Filter TopologicalSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_152632.main := by
  classical
  intro X G I _ _ _ _ R _ _ _ _ φ hφ μ hμ f hf
  let F : Filter G := (atBot : Filter (ClopenPartition X)).bind fun P =>
    principal (Set.range (fun t : Tags P => taggedSum μ f t))
  have ev (p : G → Prop) : (∀ᶠ g in F, p g) ↔
      ∃ P : ClopenPartition X, ∀ Q ≤ P, ∀ t : Tags Q, p (taggedSum μ f t) := by
    unfold F
    simp only [eventually_bind, eventually_principal, Set.forall_mem_range]
    exact mem_atBot_sets
  have hn : F.NeBot := by
    constructor
    intro he
    obtain ⟨P, hP⟩ := (ev (fun _ => False)).mp (by rw [he]; simp)
    apply hP P le_rfl
    intro C
    have hc : (C.val : Set X).Nonempty := by
      by_contra h
      exact P.ne_bot C.property (Clopens.ext (Set.not_nonempty_iff_eq_empty.mp h))
    exact ⟨hc.choose, hc.choose_spec⟩
  obtain ⟨L, hL⟩ := exists_clusterPt_of_compactSpace F
  have ht : Tendsto id F (𝓝 L) := by
    apply hφ.isInducing.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : Continuous (φ i) := (continuous_apply i).comp hφ.continuous
    obtain ⟨r, hr⟩ := stable hμ (φ i) f (hc.comp hf)
    have he := (ev (fun g => φ i g = r)).mpr hr
    have hl : ∀ᶠ g in 𝓝 L, φ i g = φ i L :=
      (hc.tendsto L).eventually (show ∀ᶠ y in 𝓝 (φ i L), y = φ i L by simp [nhds_discrete])
    obtain ⟨g, hg, hg'⟩ := ((hL.frequently hl).and_eventually he).exists
    exact tendsto_nhds_of_eventually_eq (he.mono fun _ h => h.trans (hg'.symm.trans hg))
  exact ⟨L, fun U hU => (ev (· ∈ U)).mp (ht hU)⟩
