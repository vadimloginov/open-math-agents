import OMAStatements.S_mo_352462
import Mathlib

-- Problem: mo-352462
-- Upstream: https://mathoverflow.net/questions/352462
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_352462
namespace OMA.Aux_mo_352462

variable {G X : Type*} [Group G] {A B C : Subgroup G}

lemma chain (h : SubConjSubgroup A B) (k : SubConjSubgroup B C) :
    SubConjSubgroup A C := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨f * g, fun a ha => by simpa [mul_assoc] using hf _ (hg a ha)⟩

lemma both (h : IsConjSubgroup A B) : SubConjSubgroup A B ∧ SubConjSubgroup B A := by
  obtain ⟨g, hg⟩ := h
  refine ⟨⟨g, fun a => (hg a).mp⟩, g⁻¹, fun b hb => (hg _).mpr ?_⟩
  simpa [mul_assoc] using hb

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma normClosed (K : Subgroup G) (hk : IsClosed (K : Set G)) :
    IsClosed (Subgroup.normalizer (K : Set G) : Set G) := by
  let T := {g : G | ∀ k ∈ K, g * k * g⁻¹ ∈ K}
  have ht : IsClosed T := by
    unfold T
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      hk.preimage (show Continuous (fun g : G => g * k * g⁻¹) by fun_prop)
  have he : (Subgroup.normalizer (K : Set G) : Set G) = T ∩ Inv.inv ⁻¹' T := by
    ext g
    constructor
    · intro hg
      exact ⟨fun k => (hg k).mp, fun k => ((Subgroup.normalizer (K : Set G)).inv_mem hg k).mp⟩
    · rintro ⟨h, i⟩ k
      refine ⟨h k, fun hk' => ?_⟩
      simpa [mul_assoc] using i _ hk'
  rw [he]
  exact ht.inter (ht.preimage continuous_inv)

variable [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

lemma upper (K H : Subgroup G) : IsClosed (geStratum (X := X) K H) := by
  let T := {p : G × fixedSet (X := X) K | ∀ a ∈ H,
    (p.1 * a * p.1⁻¹) • (p.2 : X) = (p.2 : X)}
  have he : geStratum (X := X) K H = Prod.snd '' T := by
    ext x
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨(g,x), hg, rfl⟩
    · rintro ⟨⟨g,y⟩, hy, rfl⟩
      exact ⟨g, hy⟩
  rw [he]
  apply isClosedMap_snd_of_compactSpace
  unfold T
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

end OMA.Aux_mo_352462

open OMA.Aux_mo_352462

theorem OMA.solution : type_of% @OMA.S_mo_352462.main := by
  intro G X _ _ _ _ _ _ _ _ _ K hk
  refine ⟨fun x => isClosed_eq (show Continuous (fun g : G => g • x) by fun_prop)
    continuous_const, normClosed K hk, ?_⟩
  intro S hs anti H π XH YH
  have hc : IsClosed (fixedSet (X := X) K) := by
    unfold fixedSet
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_id
  let _ : CompactSpace (fixedSet (X := X) K) := isCompact_iff_compactSpace.mp hc.isCompact
  have move (x y : fixedSet (X := X) K) (e : π x = π y) :
      SubConjSubgroup (MulAction.stabilizer G (x : X)) (MulAction.stabilizer G (y : X)) := by
    obtain ⟨n, rfl⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact e.symm))
    refine ⟨n.val, fun a ha => ?_⟩
    change a • (x : X) = (x : X) at ha
    change (n.val * a * n.val⁻¹) • (n.val • (x : X)) = n.val • (x : X)
    simp [mul_smul, ha]
  have closed (A : Subgroup G) : IsClosed (π '' geStratum K A) := by
    apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
    have he : π ⁻¹' (π '' geStratum K A) = geStratum K A := by
      ext x
      constructor
      · rintro ⟨y, hy, e⟩
        exact chain hy (move y x e)
      · exact fun hx => ⟨x, hx, rfl⟩
    exact he.symm ▸ upper (X := X) K A
  let R := {A : Subgroup G | A ∈ S ∧ SubConjSubgroup H A ∧ ¬ SubConjSubgroup A H}
  have fin : R.Finite := S.finite_toSet.subset fun _ h => h.1
  have union : YH = ⋃ A ∈ R, π '' geStratum K A := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      obtain ⟨A, ha, he⟩ := hs x
      obtain ⟨f, b⟩ := both he
      have hr : A ∈ R := ⟨ha, chain hx b, fun h => hn (anti _ _ hx (chain b h))⟩
      exact Set.mem_iUnion₂.mpr ⟨A, hr, x, f, rfl⟩
    · intro hz
      obtain ⟨A, ⟨_, h, hn⟩, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨x, ⟨chain h hx, fun he => hn (chain hx (both he).2)⟩, rfl⟩
  have cy : IsClosed YH := union.symm ▸ fin.isClosed_biUnion (fun A _ => closed A)
  have cp : Continuous π := continuous_quotient_mk'
  have cg : IsClosed (gtStratum (X := X) K H) := by
    have he : gtStratum (X := X) K H = π ⁻¹' YH := by
      ext x
      constructor
      · exact fun hx => ⟨x, hx, rfl⟩
      · rintro ⟨y, ⟨hy, hn⟩, e⟩
        exact ⟨chain hy (move y x e), fun h => hn (anti _ _ hy (chain (move y x e) (both h).2))⟩
    rw [he]
    exact cy.preimage cp
  refine ⟨closed H, (upper K H).isCompact.image cp, cy, cg.isCompact.image cp,
    Set.image_mono Set.sdiff_subset, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, Classical.byContradiction fun h => hn ⟨x, ⟨hx, h⟩, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, (both hx).1, rfl⟩, ?_⟩
    rintro ⟨y, ⟨hy, hn⟩, e⟩
    exact hn (anti _ _ hy (chain (move y x e) (both hx).2))
