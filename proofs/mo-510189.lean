import OMAStatements.S_mo_510189
import Mathlib

-- Problem: mo-510189
-- Upstream: https://mathoverflow.net/questions/510189
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_510189

open OMA.S_mo_510189

lemma flip {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

lemma agree {V : Type} {G : SimpleGraph V} (hg : G.Connected)
    {c d : V → Bool} (hc : IsProper2Coloring G c) (hd : IsProper2Coloring G d)
    (r : V) (hr : c r = d r) : c = d := by
  funext v
  have p := (G.reachable_iff_reflTransGen r v).mp (hg.preconnected r v)
  induction p with
  | refl => exact hr
  | tail _ e ih => rw [flip (hc _ _ e), flip (hd _ _ e), ih]

lemma pair (V : Type) (G : SimpleGraph V) (hv : Nonempty V) (hg : G.Connected)
    (c : V → Bool) (hc : IsProper2Coloring G c) :
    c ≠ (fun v => !(c v)) ∧
    IsProper2Coloring G (fun v => !(c v)) ∧
    ∀ d : V → Bool, IsProper2Coloring G d → d = c ∨ d = (fun v => !(c v)) := by
  obtain ⟨r⟩ := hv
  have hf : IsProper2Coloring G (fun v => !(c v)) := by
    intro u v e
    simpa using hc u v e
  refine ⟨?_, hf, ?_⟩
  · intro h
    have he : c r = !(c r) := congrFun h r
    cases hcr : c r <;> simp [hcr] at he
  · intro d hd
    by_cases h : c r = d r
    · exact Or.inl (agree hg hd hc r h.symm)
    · exact Or.inr (agree hg hd hf r (flip h))

end OMA.Aux_mo_510189

theorem OMA.solution : type_of% @OMA.S_mo_510189.main := by
  refine ⟨OMA.Aux_mo_510189.pair, ?_⟩
  intro Ω V G hΩ h Ω' π
  have fibers : ∀ T : Ω, ∃ x₁ x₂ : Ω', x₁ ≠ x₂ ∧ π x₁ = T ∧ π x₂ = T ∧
      ∀ x : Ω', π x = T → x = x₁ ∨ x = x₂ := by
    intro T
    obtain ⟨hv, hg, c, hc⟩ := h T
    obtain ⟨hne, hf, hall⟩ := OMA.Aux_mo_510189.pair _ _ hv hg c hc
    refine ⟨⟨⟨T, c⟩, hc⟩, ⟨⟨T, fun v => !(c v)⟩, hf⟩, ?_, rfl, rfl, ?_⟩
    · intro he
      exact hne (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2)
    · rintro ⟨⟨U, d⟩, hd⟩ he
      change U = T at he
      subst U
      rcases hall d hd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine ⟨fibers, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨T⟩ := hΩ
  obtain ⟨x, y, hne, hx, hy, _⟩ := fibers T
  exact hne ((hF x).symm.trans ((congrArg F (hx.trans hy.symm)).trans (hF y)))
