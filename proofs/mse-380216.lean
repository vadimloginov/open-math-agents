import OMAStatements.S_mse_380216
import Mathlib

-- Problem: mse-380216
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mse_380216 Topology Set
open scoped unitInterval

namespace OMA.Aux_mse_380216

variable (G P E : Type) [Group G] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace E] [MulAction G E]

structure Step where
  f : C(I × P × E, E)
  start : ∀ p x, f (0, p, x) = x
  equiv : ∀ (t : I) (g : G) p x, f (t, g • p, g • x) = g • f (t, p, x)

variable {G P E}

def Step.fixedAt (s : Step G P E) (p : P) : Prop :=
  ∀ x y, s.f (1, p, x) = s.f (1, p, y)

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
  [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G E] [ContractibleSpace E]

lemma localStep (π : P → B) (h : IsPrincipal (G := G) π) (b : B) :
    ∃ U ∈ 𝓝 b, ∃ s : Step G P E, ∀ p, π p ∈ U → s.fixedAt p := by
  obtain ⟨e, hb, he⟩ := h.charts b
  obtain ⟨K, hk, ck, sub⟩ := exists_mem_nhds_isClosed_subset (e.open_baseSet.mem_nhds hb)
  obtain ⟨U, hu, cu, su⟩ := exists_mem_nhds_isClosed_subset (mem_interior_iff_mem_nhds.mpr hk |>
    isOpen_interior.mem_nhds)
  obtain ⟨r, hr, hz, -, hi⟩ := exists_continuous_one_zero_of_isCompact cu.isCompact
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr su)
  let a : B → I := fun z => ⟨r z, hi z⟩
  have ha : Continuous a := r.continuous.subtype_mk _
  have az (z) (hn : z ∉ K) : a z = 0 :=
    Subtype.ext (hz (show z ∈ (interior K)ᶜ from fun hi' => hn (interior_subset hi')))
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic E
  let d : P → G := fun p => (e p).2
  let F : I × P × E → E := fun z =>
    d z.2.1 • H (z.1 * a (π z.2.1), (d z.2.1)⁻¹ • z.2.2)
  have off (t : I) (p : P) (x : E) (hn : π p ∉ K) : F (t,p,x) = x := by
    simp [F, az _ hn]
  have cont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hm : π z.2.1 ∈ K
    · have hd : ContinuousAt d z.2.1 :=
        (e.toOpenPartialHomeomorph.continuousAt (
          (e.mem_source.mpr (sub hm)))).snd
      have hd' : ContinuousAt (fun w : I × P × E => d w.2.1) z :=
        hd.comp (f := fun w : I × P × E => w.2.1) continuous_snd.fst.continuousAt
      unfold F
      exact hd'.smul (H.continuous.continuousAt.comp
        ((continuous_fst.mul (ha.comp (h.continuous_proj.comp continuous_snd.fst))).continuousAt.prodMk
          (hd'.inv.smul continuous_snd.snd.continuousAt)))
    · apply (continuous_snd.snd.continuousAt (x := z)).congr
      filter_upwards [(h.continuous_proj.comp continuous_snd.fst).continuousAt
        (ck.isOpen_compl.mem_nhds hm)] with w hw
      exact (off _ _ _ hw).symm
  have eqv (t : I) (g : G) (p : P) (x : E) : F (t,g • p,g • x) = g • F (t,p,x) := by
    by_cases hm : π p ∈ K
    · have hd : d (g • p) = g * d p := he g p (e.mem_source.mpr (sub hm))
      simp [F, hd, h.invariant, mul_smul]
    · rw [off _ _ _ (by rwa [h.invariant]), off _ _ _ hm]
  refine ⟨U, hu, ⟨⟨F, cont⟩, ?_, eqv⟩, ?_⟩
  · intro p x
    change F (0,p,x) = x
    simp [F]
  · intro p hp x y
    have h1 : a (π p) = 1 := Subtype.ext (hr hp)
    change F (1,p,x) = F (1,p,y)
    simp [F, h1]

omit [TopologicalSpace B] [CompactSpace B] [T2Space B] [TopologicalSpace G]
  [IsTopologicalGroup G] [ContinuousSMul G E] [ContractibleSpace E] in
lemma combine (U : B → Set B) (π : P → B) (s : B → Step G P E)
    (hs : ∀ b p, π p ∈ U b → (s b).fixedAt p) (t : Finset B) :
    ∃ r : Step G P E, ∀ p, π p ∈ ⋃ b ∈ t, U b → r.fixedAt p := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨⟨fun z => z.2.2, continuous_snd.snd⟩, fun _ _ => rfl,
      fun _ _ _ _ => rfl⟩, by simp⟩
  | @insert b t _ ih =>
    obtain ⟨r, hr⟩ := ih
    let F : C(I × P × E, E) :=
      ⟨fun z => (s b).f (z.1,z.2.1,r.f z), by fun_prop⟩
    refine ⟨⟨F, ?_, ?_⟩, ?_⟩
    · intro p x
      exact ((s b).start p _).trans (r.start p x)
    · intro u g p x
      change (s b).f (u,g • p,r.f (u,g • p,g • x)) = g • (s b).f (u,p,r.f (u,p,x))
      rw [r.equiv, (s b).equiv]
    · intro p hp x y
      change (s b).f (1,p,r.f (1,p,x)) = (s b).f (1,p,r.f (1,p,y))
      rw [Finset.set_biUnion_insert] at hp
      rcases hp with h | h
      · exact hs b p h _ _
      · rw [hr p h x y]

end OMA.Aux_mse_380216

open OMA.Aux_mse_380216

theorem OMA.solution : type_of% @OMA.S_mse_380216.main := by
  intro G B P E _ _ _ _ _ _ _ _ _ _ _ _ _ π h
  choose U hu s hs using fun b => localStep (E := E) π h b
  obtain ⟨t, ht⟩ := finite_cover_nhds hu
  obtain ⟨r, hr⟩ := combine U π s hs t
  rw [ht] at hr
  let X := EquivariantMaps G P E
  obtain ⟨c⟩ := (inferInstance : Nonempty E)
  let center : X := ⟨⟨fun p => r.f (1,p,c), by fun_prop⟩, by
    intro g p
    exact (hr (g • p) (mem_univ _) c (g • c)).trans (r.equiv 1 g p c)⟩
  let F : C((I × X) × P, E) :=
    ⟨fun z => r.f (z.1.1,z.2,z.1.2.val z.2), by unfold X EquivariantMaps; fun_prop⟩
  have heq (z : I × X) : ∀ (g : G) p, F.curry z (g • p) = g • F.curry z p := by
    intro g p
    change r.f (z.1,g • p,z.2.val (g • p)) = g • r.f (z.1,p,z.2.val p)
    rw [z.2.property, r.equiv]
  let H : C(I × X, X) := ⟨_, F.curry.continuous.subtype_mk heq⟩
  apply (contractible_iff_id_nullhomotopic X).mpr
  refine ⟨center, ⟨⟨H, ?_, ?_⟩⟩⟩
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    exact r.start p (f.val p)
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    exact hr p (mem_univ _) (f.val p) c
