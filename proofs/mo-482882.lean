import OMAStatements.S_mo_482882
import Mathlib

-- Problem: mo-482882
-- Upstream: https://mathoverflow.net/questions/482882
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_482882
open OMA.S_mo_482882 Subgroup
open scoped commutatorElement
variable {G K : Type} [Group G] [Group K]

lemma perfectImage (f : G →* K) (hf : Function.Surjective f)
    (hp : commutator G = ⊤) : commutator K = ⊤ := by
  have h := map_commutator_eq G f
  rw [hp, map_top_of_surjective f hf, MonoidHom.range_eq_top.mpr hf] at h
  exact h.symm

lemma topCenter : centerSubgroup (⊤ : Subgroup G) = center G := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_center_iff.mpr fun y =>
      congrArg (fun t : (⊤ : Subgroup G) => (t : G))
        (mem_center_iff.mp hz ⟨y, mem_top y⟩)
  · intro hx
    exact ⟨⟨x, mem_top x⟩, mem_center_iff.mpr fun y =>
      Subtype.ext (mem_center_iff.mp hx y), rfl⟩

lemma connected : IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
  let e : (⊤ : Subgroup G) ≃* G := topEquiv
  have hp : commutator (⊤ : Subgroup G) = ⊤ ↔ commutator G = ⊤ :=
    ⟨perfectImage e.toMonoidHom e.surjective, perfectImage e.symm.toMonoidHom e.symm.surjective⟩
  have es := QuotientGroup.congr (center (⊤ : Subgroup G)) (center G) e topCenter
  unfold IsNearlySimple IsQuasisimple
  rw [hp, coe_top, centralizer_univ, topCenter, es.isSimpleGroup_congr]
  exact ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun h => ⟨inferInstance, h.1, rfl, h.2⟩⟩

lemma liftCentral (H : Subgroup G) [H.Normal] (hp : commutator H = ⊤) (g : G)
    (hd : ∀ x : H, ⁅g, (x : G)⁆ ∈ centralizer (H : Set G)) :
    g ∈ centralizer (H : Set G) := by
  let d : H →* G :=
    { toFun := fun x => ⁅g, (x : G)⁆
      map_one' := by simp
      map_mul' := by
        intro x y
        change ⁅g, (x : G) * (y : G)⁆ = ⁅g, (x : G)⁆ * ⁅g, (y : G)⁆
        calc
          _ = ⁅g, (x : G)⁆ * ((x : G) * ⁅g, (y : G)⁆ * (x : G)⁻¹) := by
            simp only [commutatorElement_def]
            group
          _ = _ := by rw [mem_centralizer_iff.mp (hd y) x x.property, mul_inv_cancel_right] }
  have hk : commutator H ≤ d.ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    have hm : d x ∈ H := by
      change g * (x : G) * g⁻¹ * (x : G)⁻¹ ∈ H
      exact H.mul_mem (Subgroup.Normal.conj_mem (inferInstance : H.Normal) _ x.property g) (H.inv_mem x.property)
    exact mem_centralizer_iff.mp (hd y) _ hm
  rw [hp] at hk
  apply mem_centralizer_iff.mpr
  intro x hx
  exact (commutatorElement_eq_one_iff_mul_comm.mp
    (show ⁅g, x⁆ = 1 from hk (mem_top (⟨x, hx⟩ : H)))).symm

lemma quotientAlmost (H : Subgroup G) (h : IsNearlySimple H)
    (N : Subgroup G) [N.Normal] (he : centerSubgroup H = N) :
    IsAlmostSimpleGroup (G ⧸ N) := by
  obtain ⟨hn, hp, hc, hs⟩ := h
  let q := QuotientGroup.mk' N
  let f := q.comp H.subtype
  have hk : f.ker = center H := by
    ext x
    change q (H.subtype x) = 1 ↔ _
    rw [show q (H.subtype x) = 1 ↔ H.subtype x ∈ N from QuotientGroup.eq_one_iff _,
      ← he]
    exact ⟨fun ⟨y, hy, hyx⟩ => H.subtype_injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hr : f.range = H.map q := by
    rw [MonoidHom.range_eq_map, show f = q.comp H.subtype from rfl, ← map_map,
      ← MonoidHom.range_eq_map, H.range_subtype]
  refine ⟨f.range, hr.symm ▸ hn.map q (QuotientGroup.mk'_surjective N), ?_,
    perfectImage f.rangeRestrict f.rangeRestrict_surjective hp, ?_⟩
  · apply (QuotientGroup.quotientKerEquivRange f).isSimpleGroup_congr.mp
    exact (QuotientGroup.congr f.ker (center H) (MulEquiv.refl H)
      (by simpa using hk)).isSimpleGroup_congr.mpr hs
  · apply (eq_bot_iff_forall _).mpr
    intro z hz
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
    apply (QuotientGroup.eq_one_iff g).mpr
    rw [← he, ← hc]
    apply liftCentral H hp g
    intro x
    rw [hc, he, ← QuotientGroup.eq_one_iff]
    change q ⁅g, (x : G)⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_centralizer_iff.mp hz (f x) ⟨x, rfl⟩).symm

end OMA.Aux_mo_482882

open OMA.S_mo_482882 OMA.Aux_mo_482882 Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_482882.main := by
  refine ⟨fun _ _ => connected, ?_, ?_, ?_⟩
  · intro G _ H hz
    have e := (QuotientGroup.congr (center H) ⊥ (MulEquiv.refl H)
      (by simpa using hz)).trans QuotientGroup.quotientBot
    unfold IsNearlySimple
    rw [e.isSimpleGroup_congr, centerSubgroup, hz, Subgroup.map_bot]
    tauto
  · intro G _ H h
    have hn := h.1
    refine ⟨?_, ?_, quotientAlmost H h _ rfl⟩
    · rw [← h.2.2.1]
      infer_instance
    · rw [← h.2.2.1]
      exact center_le_centralizer _
  · intro G _ h
    refine ⟨?_, quotientAlmost ⊤ (connected.mpr h) _ topCenter⟩
    intro hc
    have hs := h.2
    obtain ⟨x, hx⟩ := exists_ne (1 : G ⧸ center G)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center G) x
    exact hx ((QuotientGroup.eq_one_iff g).mpr (mem_center_iff.mpr fun y => hc y g))
