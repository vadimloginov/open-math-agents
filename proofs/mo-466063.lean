import OMAStatements.S_mo_466063
import Mathlib

-- Problem: mo-466063
-- Upstream: https://mathoverflow.net/questions/466063
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_466063

open OMA.S_mo_466063

universe u v

variable {R : Type u} [Ring R]
variable {M Y : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup Y] [Module R Y]

private theorem section_injective {g : M →ₗ[R] Y} (h : SectionMap g) :
    Function.Injective g := by
  obtain ⟨r, hr⟩ := h
  intro x y hxy
  simpa only [hr] using congrArg r hxy

private theorem section_of_bijective {g : M →ₗ[R] Y} (h : Function.Bijective g) :
    SectionMap g := by
  let e := LinearEquiv.ofBijective g h
  exact ⟨e.symm.toLinearMap, e.symm_apply_apply⟩

variable {ι : Type} {E : ι → Type v}
  [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
  {f : ∀ i, M →ₗ[R] E i}
  (ha : MinimalLeftAlmostSplit (LinearMap.pi f))

include ha

private theorem component_nonsection (i : ι) : ¬ SectionMap (f i) := by
  rintro ⟨r, hr⟩
  exact ha.nonsection ⟨r.comp (LinearMap.proj i), hr⟩

private theorem factor_through_range [IsNoetherian R M]
    (g : M →ₗ[R] Y) (hg : ¬ SectionMap g.rangeRestrict) :
    ∃ b : (∀ i, E i) →ₗ[R] Y,
      (∀ x, b (LinearMap.pi f x) = g x) ∧ ∀ z, b z ∈ LinearMap.range g := by
  obtain ⟨c, hc⟩ := ha.factor (LinearMap.range g) g.rangeRestrict hg
  exact ⟨(LinearMap.range g).subtype.comp c, fun x => congrArg Subtype.val (hc x),
    fun z => (c z).property⟩

private theorem unit_diagonal [DecidableEq ι] (i : ι)
    (b : (∀ j, E j) →ₗ[R] E i) (hb : ∀ x, b (LinearMap.pi f x) = f i x) :
    IsUnit (b.comp (LinearMap.single R E i) : Module.End R (E i)) := by
  let s := LinearMap.single R E i
  -- Replace row i of the identity by b and use left minimality.
  let B : Module.End R (∀ j, E j) :=
    LinearMap.id + s.comp (b - LinearMap.proj i)
  have hB := ha.minimal B (by
    intro x
    change LinearMap.pi f x + s (b (LinearMap.pi f x) - f i x) = LinearMap.pi f x
    rw [hb, sub_self, map_zero, add_zero])
  have hs (y : E i) : B (s y) = s (b (s y)) := by
    change s y + s (b (s y) - (s y) i) = _
    rw [show (s y) i = y by simp [s]]
    rw [← map_add]
    congr 1
    abel
  have hoff (z : ∀ j, E j) (j : ι) (hj : j ≠ i) : B z j = z j := by
    change z j + (s (b z - z i)) j = z j
    simp [s, hj]
  apply (Module.End.isUnit_iff _).2
  constructor
  · intro x y h
    change b (s x) = b (s y) at h
    have hxy := hB.1 ((hs x).trans ((congrArg s h).trans (hs y).symm))
    simpa [s] using congrFun hxy i
  · intro y
    obtain ⟨z, hz⟩ := hB.2 (s y)
    have hz' : z = s (z i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [s]
      · rw [← hoff z j hj, hz]
        simp [s, hj]
    refine ⟨z i, ?_⟩
    rw [hz', hs] at hz
    simpa [s] using congrFun hz i

private theorem mem_closure_of_surjective [Fintype ι]
    (hs : ∀ i, Function.Surjective (f i)) [Module.Finite R Y]
    (g : M →ₗ[R] Y) (hg : ¬ SectionMap g) :
    g ∈ AddSubmonoid.closure {h : M →ₗ[R] Y | LinearMap.ker h ≠ ⊥} := by
  classical
  obtain ⟨b, hb⟩ := ha.factor Y g hg
  have hker (i : ι) : LinearMap.ker (f i) ≠ ⊥ := by
    intro hi
    exact component_nonsection ha i
      (section_of_bijective ⟨LinearMap.ker_eq_bot.1 hi, hs i⟩)
  let a (i : ι) : M →ₗ[R] Y := (b.comp (LinearMap.single R E i)).comp (f i)
  have hsum : (∑ i, a i) = g := by
    ext x
    rw [LinearMap.sum_apply, ← hb x]
    change (∑ i, b (LinearMap.single R E i (f i x))) = _
    rw [← map_sum]
    congr 1
    exact Finset.univ_sum_single (fun i => f i x)
  rw [← hsum]
  apply AddSubmonoid.sum_mem
  intro i _
  apply AddSubmonoid.subset_closure
  intro hbot
  apply hker i
  rw [LinearMap.ker_eq_bot] at hbot ⊢
  exact fun x y hxy => hbot (show a i x = a i y by simp [a, hxy])

private theorem surjective_of_mem_closure [IsNoetherian R M]
    (i : ι) [IsLocalRing (Module.End R (E i))]
    (hi : f i ∈ AddSubmonoid.closure {h : M →ₗ[R] E i | LinearMap.ker h ≠ ⊥}) :
    Function.Surjective (f i) := by
  classical
  let s := LinearMap.single R E i
  have range_surj (g : M →ₗ[R] E i)
      (b : (∀ j, E j) →ₗ[R] E i) (hb : ∀ z, b z ∈ LinearMap.range g)
      (hu : IsUnit (b.comp s : Module.End R (E i))) : Function.Surjective g := by
    intro y
    obtain ⟨z, hz⟩ := ((Module.End.isUnit_iff _).1 hu).2 y
    have hy := hb (s z)
    change b (s z) = y at hz
    rw [hz] at hy
    exact LinearMap.mem_range.1 hy
  by_contra hn
  have hinj : Function.Injective (f i) := by
    by_contra h
    have hns : ¬ SectionMap (f i).rangeRestrict :=
      fun hr => h (fun x y hxy => section_injective hr (Subtype.ext hxy))
    obtain ⟨b, hb, hr⟩ := factor_through_range ha (f i) hns
    exact hn (range_surj (f i) b hr (unit_diagonal ha i b hb))
  -- The factor maps with nonunit diagonal form an additive submonoid after composition.
  let A : AddSubmonoid (M →ₗ[R] E i) :=
    { carrier := {g | ∃ b : (∀ j, E j) →ₗ[R] E i,
        (∀ x, b (LinearMap.pi f x) = g x) ∧
        ¬ IsUnit (b.comp s : Module.End R (E i))}
      zero_mem' := ⟨0, fun _ => rfl, by simp⟩
      add_mem' := by
        rintro g h ⟨b, hb, hbu⟩ ⟨c, hc, hcu⟩
        refine ⟨b + c, fun x => by simp [hb x, hc x], ?_⟩
        rw [LinearMap.add_comp]
        exact IsLocalRing.nonunits_add hbu hcu }
  have hle : AddSubmonoid.closure {h : M →ₗ[R] E i | LinearMap.ker h ≠ ⊥} ≤ A := by
    apply AddSubmonoid.closure_le.2
    intro g hg
    change LinearMap.ker g ≠ ⊥ at hg
    have hnotinj := fun h => hg (LinearMap.ker_eq_bot.2 h)
    have hns : ¬ SectionMap g.rangeRestrict :=
      fun hr => hnotinj (fun x y hxy => section_injective hr (Subtype.ext hxy))
    obtain ⟨b, hb, hr⟩ := factor_through_range ha g hns
    refine ⟨b, hb, fun hu => ?_⟩
    have hsurj := range_surj g b hr hu
    let : IsNoetherian R (E i) := isNoetherian_of_surjective g (LinearMap.range_eq_top.2 hsurj)
    exact hnotinj (IsNoetherian.injective_of_surjective_of_injective (f i) g hinj hsurj)
  obtain ⟨b, hb, hbu⟩ := hle hi
  exact hbu (unit_diagonal ha i b hb)

private theorem obstruction (hs : ∀ i, Function.Surjective (f i))
    (hin : Function.Injective (LinearMap.pi f))
    (h : ∃ x : M, x ≠ 0 ∧ ∀ S : Submodule R M, S ≠ ⊥ → x ∈ S) : False := by
  obtain ⟨x, hx, hmem⟩ := h
  apply hx
  apply hin
  funext i
  have hk : LinearMap.ker (f i) ≠ ⊥ := fun hbot =>
    component_nonsection ha i
      (section_of_bijective ⟨LinearMap.ker_eq_bot.1 hbot, hs i⟩)
  change f i x = f i 0
  rw [map_zero]
  exact LinearMap.mem_ker.1 (hmem _ hk)

omit ha in
private theorem interval_obstruction (K : Type v) [Field K] (n : ℕ)
    (e : M ≃+ (Fin (n + 1) → K))
    (h : ∀ (j : Fin (n + 1)) (c : K), ∃ r : R, ∀ y : M,
      e (r • y) = Pi.single (Fin.last n) (c * e y j)) :
    ∃ x : M, x ≠ 0 ∧ ∀ S : Submodule R M, S ≠ ⊥ → x ∈ S := by
  let x := e.symm (Pi.single (Fin.last n) (1 : K))
  have hx : e x = Pi.single (Fin.last n) (1 : K) := e.apply_symm_apply _
  refine ⟨x, ?_, ?_⟩
  · intro hzero
    rw [hzero, map_zero] at hx
    have heq := congrFun hx (Fin.last n)
    simp at heq
  · intro S hS
    obtain ⟨y, hy, hy0⟩ := S.ne_bot_iff.1 hS
    have hcoord : ∃ j, e y j ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hy0
      apply e.injective
      rw [map_zero]
      exact funext hc
    obtain ⟨j, hj⟩ := hcoord
    obtain ⟨r, hr⟩ := h j (e y j)⁻¹
    have heq : r • y = x := by
      apply e.injective
      rw [hr, hx, inv_mul_cancel₀ hj]
    exact heq ▸ S.smul_mem r hy

end OMA.Aux_mo_466063

open OMA.Aux_mo_466063 OMA.S_mo_466063 in
theorem OMA.solution : type_of% @OMA.S_mo_466063.main := by
  classical
  intro R _ M _ _ _ ι _ E _ _ _ _ f ha hin
  have hobs (h : ∃ x : M, x ≠ 0 ∧ ∀ S : Submodule R M, S ≠ ⊥ → x ∈ S) :
      ∃ i, ¬ Function.Surjective (f i) := by
    by_contra hc
    push Not at hc
    exact obstruction ha hc hin h
  refine ⟨⟨?_, ?_⟩, hobs, ?_⟩
  · intro hs Y _ _ _ g hg
    exact mem_closure_of_surjective ha hs g hg
  · intro h i
    exact surjective_of_mem_closure ha i (h (E i) (f i) (component_nonsection ha i))
  · intro K _ n e h
    exact hobs (interval_obstruction K n e h)
