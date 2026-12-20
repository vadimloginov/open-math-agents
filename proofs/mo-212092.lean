import OMAStatements.S_mo_212092
import Mathlib

-- Problem: mo-212092
-- Upstream: https://mathoverflow.net/questions/212092
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct


theorem OMA.solution : type_of% @OMA.S_mo_212092.main := by
  intro Y T M p q _ _ _ _ R F _ _ _ _ _ _ I U A N _ _ _ _ ρ g hinj hc hcover he free good
  have crit (i : I) (y : U i) :
      ρ i y ∉ Module.support (A i) (N i) ↔ Function.Surjective (g i y) := by
    obtain ⟨e⟩ := he i y
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      e.nontrivial_congr, not_nontrivial_iff_subsingleton,
      IsLocalRing.subsingleton_tensorProduct, ← LinearMap.range_eq_top]
    constructor
    · intro hs
      apply top_unique
      intro x _
      exact (Submodule.Quotient.mk_eq_zero _).mp (hs.elim _ _)
    · intro ht
      rw [ht]
      infer_instance
  have hf : IsOpen free := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨b⟩
    obtain ⟨i, h, hb⟩ := hcover y b.toLinearMap
    refine ⟨Subtype.val '' (ρ i ⁻¹' (Module.support (A i) (N i))ᶜ), ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, ha⟩ := hinj z.val
      have hs := (crit i z).mp hz
      exact ⟨LinearEquiv.ofBijective (g i z)
        ⟨IsNoetherian.injective_of_surjective_of_injective a _ ha hs, hs⟩⟩
    · apply (U i).isOpen.isOpenMap_subtype_val
      apply IsOpen.preimage (hc i)
      exact Module.isClosed_support.isOpen_compl
    · refine ⟨⟨y,h⟩, (crit i _).mpr ?_, rfl⟩
      rw [hb]
      exact b.surjective
  have hg : IsOpen good := by
    have eq : good = (p '' freeᶜ)ᶜ := by
      ext t
      simp [good, Set.mem_image]
      grind
    rw [eq]
    exact (p.isClosedMap _ hf.isClosed_compl).isOpen_compl
  refine ⟨hf, hg, ⟨q '' good, q.isOpenMap _ hg⟩, fun m => ?_⟩
  exact exists_congr fun _ => and_comm
