import OMAStatements.S_mo_275675
import Mathlib
-- ID: mo-275675
-- UTC: 2026-12-26T16:01:52Z
-- SHA: 96d8abe07ca187b36bdf89ca449fc6d9ca492f72
-- Model: GPT-6
-- Decomposition by orientation patterns. Finiteness, small-order isotopy
-- and enumeration, the extension estimate and asymptotic bounds remain.
namespace OMA
open S_mo_275675 Set

theorem partial_1 (n : ℕ) :
    Continuous (fun p : Configuration n => orientationPattern p.val) := by
  apply continuous_pi
  intro t
  let d := fun p : Configuration n => areaDet (p.val t.val.1)
    (p.val t.val.2.1) (p.val t.val.2.2)
  have hd : Continuous d := by
    have hp (i : Fin n) : Continuous (fun p : Configuration n => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    unfold d areaDet
    exact (((hp _).fst.sub (hp _).fst).mul ((hp _).snd.sub (hp _).snd)).sub
      (((hp _).snd.sub (hp _).snd).mul ((hp _).fst.sub (hp _).fst))
  have hn : ∀ p, d p ≠ 0 := fun p => p.property t
  rw [continuous_bool_rng true]
  change IsClopen ((fun p => decide (0 < d p)) ⁻¹' {true})
  have he : ((fun p => decide (0 < d p)) ⁻¹' {true}) = {p | 0 < d p} := by
    ext; simp
  rw [he]
  refine ⟨?_, isOpen_lt continuous_const hd⟩
  have he' : {p | 0 < d p} = {p | 0 ≤ d p} := by
    ext p
    exact (lt_iff_le_and_ne.trans (and_iff_left (hn p).symm))
  rw [he']
  exact isClosed_le continuous_const hd

theorem partial_2 (n : ℕ) :
    Nonempty (ConnectedComponents (Configuration n) ≃
      Σ s : OrientationPattern n, ConnectedComponents (realization s)) := by
  let f := fun p : Configuration n => orientationPattern p.val
  let U := fun s : OrientationPattern n => f ⁻¹' {s}
  have hc : ∀ s, IsClopen (U s) := fun s =>
    (isClopen_discrete _).preimage (partial_1 n)
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j h
    exact disjoint_left.mpr fun x (hi : f x = i) (hj : f x = j) => h (hi.symm.trans hj)
  have hu : ⋃ s, U s = univ := iUnion_eq_univ_iff.mpr fun x => ⟨f x, rfl⟩
  refine ⟨(ConnectedComponents.equivOfIsClopen hc hd hu).trans
    (Equiv.sigmaCongrRight fun s => ?_)⟩
  let e : U s ≃ₜ realization s :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e.continuous.connectedComponentsMap, e.symm.continuous.connectedComponentsMap,
    by
      intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rfl,
    by
      intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rfl⟩

theorem partial_3 (n : ℕ) (h : Finite (ConnectedComponents (Configuration n))) :
    componentCount n =
      ∑ s : OrientationPattern n, Nat.card (ConnectedComponents (realization s)) := by
  obtain ⟨e⟩ := partial_2 n
  let := Finite.of_equiv _ e
  let : ∀ s : OrientationPattern n, Finite (ConnectedComponents (realization s)) :=
    fun s => Finite.of_injective (Sigma.mk (β := fun t => ConnectedComponents (realization t)) s)
      (by intro x y he; simpa using he)
  exact (Nat.card_congr e).trans Nat.card_sigma

theorem partial_4 (n : ℕ) (h : ∀ s : OrientationPattern n,
    (realization s).Nonempty → IsPathConnected (realization s)) :
    Finite (ConnectedComponents (Configuration n)) ∧ componentCount n = labeledTypeCount n := by
  obtain ⟨e⟩ := partial_2 n
  let f : (Σ s : OrientationPattern n, ConnectedComponents (realization s)) →
      {s : OrientationPattern n // (realization s).Nonempty} :=
    fun x => ⟨x.1, nonempty_subtype.mp (ConnectedComponents.nonempty_iff_nonempty.mp ⟨x.2⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨s, x⟩ ⟨t, y⟩ he
      have eq : s = t := congrArg Subtype.val he
      subst t
      have hs := (f ⟨s,x⟩).property
      have : PathConnectedSpace (realization s) :=
        isPathConnected_iff_pathConnectedSpace.mp (h s hs)
      exact congrArg (Sigma.mk s) (Subsingleton.elim x y)
    · rintro ⟨s, p, hp⟩
      exact ⟨⟨s, .mk ⟨p,hp⟩⟩, rfl⟩
  let E := e.trans (Equiv.ofBijective f hf)
  exact ⟨Finite.of_equiv _ E.symm, Nat.card_congr E⟩
end OMA
#print axioms OMA.partial_3
#print axioms OMA.partial_4
