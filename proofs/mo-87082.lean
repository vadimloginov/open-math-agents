import OMAStatements.S_mo_87082
import Mathlib

-- Problem: mo-87082
-- Upstream: https://mathoverflow.net/questions/87082
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_87082 Filter TopologicalSpace
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_87082.main := by
  intro U X _ _ _ _ π _ hπ F hF
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    exact hπ.comp (hF.1 f hf)
  intro u hu
  choose v hv heq using hu
  obtain ⟨s, f, hs, hf, hlim⟩ := hF.2 v hv
  refine ⟨s, π ∘ f, hs, hπ.comp hf, ?_⟩
  let V : ℕ → C(U, unitDisk) := fun n =>
    ⟨v (s n), (hF.1 _ (hv (s n))).continuous⟩
  let g : C(U, unitDisk) := ⟨f, hf.continuous⟩
  let p : C(unitDisk, X) := ⟨π, hπ.continuous⟩
  have ht : Tendsto V atTop (𝓝 g) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hlim
  have hp : Tendsto (fun n => p.comp (V n)) atTop (𝓝 (p.comp g)) :=
    (p.continuous_postcomp.tendsto g).comp ht
  have eu : u ∘ s = fun n => π ∘ v (s n) := funext fun n => (heq (s n)).symm
  rw [eu]
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hp
