import OMAStatements.S_mo_46415
import Mathlib

-- Problem: mo-46415
-- Upstream: https://mathoverflow.net/questions/46415
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits
universe u v w t


theorem OMA.solution : type_of% @OMA.S_mo_46415.main := by
  intro C _ _ A M B D a π j _ _ _ z
  have key : OMA.S_mo_46415.Realises a π j ↔ ∃ s : D ⟶ cokernel a, s ≫ cokernel.desc a π z = j := by
    constructor
    · rintro ⟨N, n, q, hn, hq, h, -, ⟨v, hv⟩⟩
      have hk : kernel.ι q ≫ n ≫ cokernel.π a = 0 := by
        rw [← Category.assoc, ← hv, Category.assoc, cokernel.condition, comp_zero]
      refine ⟨Abelian.epiDesc q _ hk, ?_⟩
      rw [← cancel_epi q, ← Category.assoc, Abelian.comp_epiDesc, Category.assoc,
        cokernel.π_desc, h]
    · rintro ⟨s, hs⟩
      have : Mono s := mono_of_mono_fac hs
      have hsq : pullback.fst (cokernel.π a) s ≫ π = pullback.snd (cokernel.π a) s ≫ j := by
        rw [← hs, ← Category.assoc, ← pullback.condition, Category.assoc, cokernel.π_desc]
      have hk : (kernel.ι (pullback.snd (cokernel.π a) s) ≫ pullback.fst (cokernel.π a) s) ≫
          cokernel.π a = 0 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, kernel.condition, zero_comp]
      refine ⟨pullback (cokernel.π a) s, pullback.fst _ _, pullback.snd _ _, inferInstance,
        Abelian.epi_pullback_of_epi_f _ _, hsq,
        ⟨pullback.lift a 0 (by simp), pullback.lift_fst _ _ _⟩,
        ⟨Abelian.monoLift a _ hk, Abelian.monoLift_comp a _ hk⟩⟩
  refine ⟨key, fun H _ F _ _ => key.trans ?_⟩
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨F.map s, by rw [← F.map_comp, hs]⟩
  · rintro ⟨s, hs⟩
    refine ⟨F.preimage s, F.map_injective ?_⟩
    rw [F.map_comp, F.map_preimage, hs]
