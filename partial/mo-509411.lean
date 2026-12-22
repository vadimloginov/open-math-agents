import OMAStatements.S_mo_509411
import Mathlib

-- ID: mo-509411
-- UTC: 2026-12-22T15:23:06Z
-- SHA: fe09eb75d93b9b2166914c343d49cefb2c3089ca
-- Model: GPT-6

-- The remaining case has unequal cardinalities, the larger above the
-- continuum, and nonconstant paths in both spaces.
open ContinuousMap Topology
open scoped unitInterval
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

-- A homotopy inverse contracts each fiber if paths in the target are constant.
theorem OMA.partial_1 (e : X ≃ₕ Y)
    (h : ∀ p : C(I, Y), ∀ s t : I, p s = p t) (y : Y) :
    ContractibleSpace {x : X // e x = y} := by
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨K⟩ := e.right_inv
  have hy : e (e.symm y) = y := by
    let p : C(I, Y) := ⟨fun t => K (t, y), by fun_prop⟩
    exact (K.map_zero_left y).symm.trans ((h p 0 1).trans (K.map_one_left y))
  let F := {x : X // e x = y}
  have stays (t : I) (x : F) : e (H (t, x.val)) = y := by
    let p : C(I, Y) := ⟨fun s => e (H (s, x.val)), by unfold F at x; fun_prop⟩
    exact (h p t 1).trans ((congrArg e (H.map_one_left x.val)).trans x.property)
  apply (contractible_iff_id_nullhomotopic F).mpr
  refine ⟨⟨e.symm y, hy⟩, Homotopic.symm ⟨?_⟩⟩
  exact {
    toFun := fun z => ⟨H (z.1, z.2.val), stays z.1 z.2⟩
    continuous_toFun := by unfold F; fun_prop
    map_zero_left := fun x => Subtype.ext ((H.map_zero_left x.val).trans
      (congrArg e.symm x.property))
    map_one_left := fun x => Subtype.ext (H.map_one_left x.val) }

theorem OMA.partial_2 [T2Space X] [CompactSpace X]
    (h : ¬ ∀ p : C(I, X), ∀ s t : I, p s = p t) : Nonempty (I ↪ X) := by
  push Not at h
  obtain ⟨p, s, t, hst⟩ := h
  obtain ⟨f, hs, ht, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := p s)) (isClosed_singleton (x := p t))
    (Set.disjoint_singleton.mpr hst)
  have covers (r : I) : ∃ x : X, f x = r.val := by
    have hr := intermediate_value_univ s t (f.continuous.comp p.continuous)
    have h0 : f (p s) = 0 := hs (Set.mem_singleton _)
    have h1 : f (p t) = 1 := ht (Set.mem_singleton _)
    simp only [Function.comp_apply, h0, h1] at hr
    obtain ⟨u, hu⟩ := hr r.property
    exact ⟨p u, hu⟩
  choose g hg using covers
  exact ⟨⟨g, fun a b hab => Subtype.ext ((hg a).symm.trans
    ((congrArg f hab).trans (hg b)))⟩⟩

omit [TopologicalSpace X] in
theorem OMA.partial_3 (f : X → Y) (x : X) :
    ContractibleSpace {y : Y // f x = y} := by
  let : Nonempty {y : Y // f x = y} := ⟨⟨f x, rfl⟩⟩
  let : Subsingleton {y : Y // f x = y} :=
    ⟨fun a b => Subtype.ext (a.property.symm.trans b.property)⟩
  infer_instance

variable [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]

theorem OMA.partial_4 (e : X ≃ₕ Y)
    (small : Nonempty (X ≃ Y) ∨ (Nonempty (X ↪ I) ∧ Nonempty (Y ↪ I))) :
    ∃ relation : Set (X × Y),
      (∀ x : X, ContractibleSpace {y : Y // (x, y) ∈ relation}) ∧
      (∀ y : Y, ContractibleSpace {x : X // (x, y) ∈ relation}) := by
  by_cases hy : ∀ p : C(I, Y), ∀ s t : I, p s = p t
  · exact ⟨{z | e z.1 = z.2}, OMA.partial_3 e, OMA.partial_1 e hy⟩
  by_cases hx : ∀ p : C(I, X), ∀ s t : I, p s = p t
  · exact ⟨{z | e.symm z.2 = z.1}, OMA.partial_1 e.symm hx, OMA.partial_3 e.symm⟩
  obtain ⟨b⟩ : Nonempty (X ≃ Y) := by
    rcases small with he | ⟨⟨i⟩, ⟨j⟩⟩
    · exact he
    obtain ⟨k⟩ := OMA.partial_2 hx
    obtain ⟨l⟩ := OMA.partial_2 hy
    obtain ⟨f, hf⟩ := Function.Embedding.schroeder_bernstein
      (i.trans l).injective (j.trans k).injective
    exact ⟨Equiv.ofBijective f hf⟩
  refine ⟨{z | b z.1 = z.2}, OMA.partial_3 b, fun y => ?_⟩
  change ContractibleSpace {x : X // b x = y}
  let : Nonempty {x : X // b x = y} := ⟨⟨b.symm y, b.apply_symm_apply y⟩⟩
  let : Subsingleton {x : X // b x = y} :=
    ⟨fun a c => Subtype.ext (b.injective (a.property.trans c.property.symm))⟩
  infer_instance

theorem OMA.partial_5 [SecondCountableTopology X] : Nonempty (X ↪ I) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let _ := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨b⟩ : Nonempty (ℝ ≃ I) := Cardinal.eq.mp
    (Cardinal.mk_real.trans (Cardinal.mk_Icc_real zero_lt_one).symm)
  exact ⟨Function.Embedding.trans
    ⟨_, (MeasureTheory.measurableEmbedding_embeddingReal X).injective⟩ b.toEmbedding⟩

theorem OMA.partial_6 [SecondCountableTopology X] [SecondCountableTopology Y]
    (he : Nonempty (X ≃ₕ Y)) :
    ∃ relation : Set (X × Y),
      (∀ x : X, ContractibleSpace {y : Y // (x, y) ∈ relation}) ∧
      (∀ y : Y, ContractibleSpace {x : X // (x, y) ∈ relation}) :=
  he.elim fun e => OMA.partial_4 e (.inr ⟨OMA.partial_5, OMA.partial_5⟩)
