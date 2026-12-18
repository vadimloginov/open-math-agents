import OMAStatements.S_mo_377302
import Mathlib

-- Problem: mo-377302
-- Upstream: https://mathoverflow.net/questions/377302
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_377302.main := by
  have key : ∀ u v w t : ℂ, u + v + w + t = 0 →
      Function.Bijective (OMA.S_mo_377302.forget u v w t) := by
    intro u v w t h
    constructor
    · rintro ⟨⟨x, ⟨a, b, c⟩⟩, h1⟩ ⟨⟨y, ⟨a', b', c'⟩⟩, h2⟩ hxy
      simp only [OMA.S_mo_377302.forget] at hxy
      subst hxy
      have e1 := h1.1
      have e2 := h1.2.1
      have e3 := h1.2.2.1
      have f1 := h2.1
      have f2 := h2.2.1
      have f3 := h2.2.2.1
      simp only [OMA.S_mo_377302.eval] at e1 e2 e3 f1 f2 f3
      have ha : a = a' := neg_inj.mp (e1.trans f1.symm)
      have hc : c = c' := e2.trans f2.symm
      subst ha hc
      have hb : b = b' := by
        have := e3.trans f3.symm
        simpa using this
      subst hb
      rfl
    · intro x
      refine ⟨⟨⟨x, ⟨-u, w * (1 - x.val) + u - v * x.val, v * x.val⟩⟩, ?_⟩, rfl⟩
      refine ⟨by ring, rfl, ?_, ?_⟩
      · simp only [OMA.S_mo_377302.eval]; ring
      · simp only [OMA.S_mo_377302.eval]
        have : t = -(u + v + w) := by rw [← sub_eq_zero, ← h]; ring
        subst this; ring
  refine ⟨key, key _ _ _ _ (by norm_num), key _ _ _ _ (by norm_num), ?_⟩
  intro x
  obtain ⟨⟨⟨_, p⟩, hp⟩, e⟩ := (key 3 (-1) (-1) (-1) (by norm_num)).2 x
  obtain ⟨⟨⟨_, q⟩, hq⟩, e'⟩ := (key 1 1 (-1) (-1) (by norm_num)).2 x
  simp only [OMA.S_mo_377302.forget] at e e'
  subst e e'
  refine ⟨p, q, hp, hq, ?_⟩
  intro hpq
  subst hpq
  have := hp.1.symm.trans hq.1
  norm_num at this
