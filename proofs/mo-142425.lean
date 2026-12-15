import OMAStatements.S_mo_142425
import Mathlib

-- Problem: mo-142425
-- Upstream: https://mathoverflow.net/questions/142425
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_142425

namespace OMA.Aux_mo_142425

def lineProfile : CohomologyProfile where
  dimH i d := if i = 2 then (-d).toNat else 0
  dimSheafH j d := if j = 0 then d.toNat else if j = 1 then (-d).toNat else 0
  dimMod d := d.toNat
  serre_comparison j hj d := by
    simp [show j ≠ 0 by omega, show j + 1 = 2 ↔ j = 1 by omega]
  exact_euler d := by simp

end OMA.Aux_mo_142425

open OMA.Aux_mo_142425

theorem OMA.solution : type_of% @OMA.S_mo_142425.main := by
  have forward (P : CohomologyProfile) (m : Int) (h : ModuleRegular P m) :
      SheafRegular P m := by
    intro j hj d hd
    rw [P.serre_comparison j hj d]
    exact h _ _ (by omega)
  have gap (P : CohomologyProfile) (m : Int) :
      ModuleRegular P m ↔ SheafRegular P m ∧
        (∀ d : Int, d > m → P.dimH 0 d = 0) ∧
        (∀ d : Int, d ≥ m → P.dimH 1 d = 0) := by
    constructor
    · intro h
      exact ⟨forward P m h, fun d hd => h 0 d (by omega), fun d hd => h 1 d (by omega)⟩
    · rintro ⟨hs, h₀, h₁⟩ i d hd
      match i with
      | 0 => exact h₀ d (by omega)
      | 1 => exact h₁ d (by omega)
      | j + 2 =>
        rw [← P.serre_comparison (j + 1) (by omega) d]
        exact hs _ (by omega) d (by omega)
  have lower (P : CohomologyProfile) (r : Int) (hn : P.dimSheafH 0 (r - 1) ≠ 0)
      (m : Int) (hm : m < r) (h : ModuleRegular (truncateProfile P r) m) : False := by
    apply hn
    simpa [truncateProfile, show r - 1 < r by omega] using h 1 (r - 1) (by omega)
  refine ⟨forward, gap, ?_, fun P r => ⟨fun _ => Iff.rfl, lower P r⟩, ?_⟩
  · intro P h₀ h₁ m
    exact ⟨forward P m, fun hs => (gap P m).mpr ⟨hs, fun d _ => h₀ d, fun d _ => h₁ d⟩⟩
  · intro r hr
    have regular (m : Int) (hm : 1 ≤ m) : SheafRegular lineProfile m := by
      intro j hj d hd
      simp only [lineProfile]
      split
      · omega
      · split <;> omega
    refine ⟨truncateProfile lineProfile r, regular 1 (by omega), ?_, ?_, lower lineProfile r ?_⟩
    · intro h
      have hz := h 1 (by omega) (-1) (by omega)
      change (1 : Nat) = 0 at hz
      omega
    · apply (gap _ _).mpr
      refine ⟨regular r (by omega), fun _ _ => rfl, ?_⟩
      intro d hd
      simp [truncateProfile, show ¬ d < r by omega]
    · change (r - 1).toNat ≠ 0
      omega
