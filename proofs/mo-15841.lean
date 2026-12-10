import OMAStatements.S_mo_15841
import Mathlib

-- Problem: mo-15841
-- Upstream: https://mathoverflow.net/questions/15841
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_15841.main := by
  intro X t₁ t₂ hle hc ht2
  apply le_antisymm hle
  rw [TopologicalSpace.le_def]
  intro U hU
  have hcont : @Continuous X X t₁ t₂ id := continuous_id_iff_le.mpr hle
  have hcl : @IsClosed X t₁ Uᶜ := @IsOpen.isClosed_compl X t₁ U hU
  have hk : @IsCompact X t₁ Uᶜ := @IsClosed.isCompact X t₁ Uᶜ hc hcl
  have hk2 : @IsCompact X t₂ (id '' Uᶜ) := @IsCompact.image X X t₁ t₂ _ id hk hcont
  rw [Set.image_id] at hk2
  have := @IsCompact.isClosed X t₂ ht2 _ hk2
  simpa using (@isOpen_compl_iff X Uᶜ t₂).mpr this
