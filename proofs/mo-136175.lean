import OMAStatements.S_mo_136175
import Mathlib

-- Problem: mo-136175
-- Upstream: https://mathoverflow.net/questions/136175
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_136175.main := by
  refine ⟨fun k _ x y => ⟨fun ⟨u, z, h, hz, hu⟩ => ?_, fun h => ⟨0, 0, ?_, rfl, rfl⟩⟩, ?_⟩
  · subst hz hu
    simpa using h
  · rcases h with h | h <;> simp [h]
  intro K V W _ _ _ _ _ q F G r δ h0 h1 h2 h3 hF hG
  have rinj : ∀ a b, r a = r b → a = b := by
    intro a b hab
    have : r (a - b) = 0 := by simp [hab]
    obtain ⟨c, hc⟩ := (h0 (a - b)).1 this
    simp at hc
    exact sub_eq_zero.1 hc.symm
  have dinj : ∀ a b, δ a = δ b → a = b := by
    intro a b hab
    have : δ (a - b) = 0 := by simp [hab]
    obtain ⟨c, hc⟩ := (h2 (a - b)).1 this
    simp at hc
    exact sub_eq_zero.1 hc.symm
  obtain ⟨v, hv⟩ := (h1 ((1 : K), (1 : K))).1 (by simp)
  obtain ⟨u, hu⟩ := (h3 (1 : K)).1 (by simp)
  have vne : v ≠ 0 := by
    intro h; subst h; simp [Prod.ext_iff] at hv
  have une : u ≠ 0 := by
    intro h; subst h; simp at hu
  have Fv : F v = v := rinj _ _ (hF v)
  have Gu : G u = u := dinj _ _ (hG u)
  constructor
  · intro w ⟨ha, hb⟩
    have := ha 0 v vne (by simp [Fv])
    have := hb 0 u une (by simp [Gu])
    omega
  · intro w ⟨ha, hb⟩
    have := ha 2 u une (by simp [Gu])
    have := hb (-2) v vne (by simp [Fv])
    omega
