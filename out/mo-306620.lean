import OMAStatements.S_mo_306620
-- ID: mo-306620
-- UTC: 2026-12-21T05:33:04Z
-- SHA: 204eb18719af49b30b23511e673be0767c0e6069
-- Model: unknown

open OMA.S_mo_306620 MvPolynomial Function

theorem OMA.solution : type_of% @OMA.S_mo_306620.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun S => ⟨LinearMap.id, MonoidHom.id _, fun a b => ⟨b, fun _ h => h⟩,
        fun _ _ => rfl⟩, fun {S T U} f g =>
        ⟨g.M.comp f.M, f.s.comp g.s, ?_, ?_⟩,
        fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
    · intro a b
      obtain ⟨c, hc⟩ := f.upper a b
      obtain ⟨d, hd⟩ := g.upper a c
      exact ⟨d, fun x hx => hd _ (hc x hx)⟩
    · intro h x
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, g.equiv, f.equiv]
  · intro S D L s hD hL he
    refine ⟨⟨D.toLinearMap.comp (LinearMap.id + L), s, ?_, he⟩, fun _ => rfl, rfl⟩
    intro a b
    obtain ⟨d, hd⟩ := hL a b
    refine ⟨max b d, ?_⟩
    intro x hx r hr
    change S.P r (D (x + L x)) ≠ 0 at hr
    rw [hD, map_add] at hr
    by_cases h : S.P r x = 0
    · have h' : S.P r (L x) ≠ 0 := by
        intro e
        exact hr (by rw [h, e, zero_add, map_zero])
      exact ⟨(hd x hx r h').1.le, le_max_of_le_right (hd x hx r h').2⟩
    exact ⟨(hx r h).1, le_max_of_le_left (hx r h).2⟩
  · intro S T f
    constructor
    · intro hi ha g e
      have es : f.s = g.s := by
        ext t
        apply ha
        ext x
        apply hi
        rw [← f.equiv, e, ← g.equiv]
      cases f
      cases g
      congr
    · intro X W π γ hc hp
      exact ⟨fun x y z => by rw [← map_mul, hc], fun x y v => by rw [← f.equiv, hp]⟩
  · constructor
    · intro n
      constructor
      · ext i
        simp [shift]
      intro g h
      ext i
      simp [shift, add_assoc]
    intro m n i
    let s : Trans n →* Trans m :=
      ⟨⟨fun g => Multiplicative.ofAdd (g.toAdd ∘ i), rfl⟩, fun _ _ => rfl⟩
    refine ⟨⟨(rename i).toLinearMap, s, ?_, ?_⟩, rename_injective _ i.injective,
      ?_, fun _ => rfl, fun _ => rfl⟩
    · intro a b
      refine ⟨b, ?_⟩
      intro x hx r hr
      apply hx r
      intro e
      apply hr
      by_cases h : 0 ≤ r ∧ (⌊r⌋₊ : ℝ) = r
      · simp only [poly, if_pos h] at e ⊢
        change homogeneousComponent ⌊r⌋₊ (rename i (R := ℝ) x) = 0
        exact (rename_homogeneousComponent (φ := ⇑i) (R := ℝ) ⌊r⌋₊ x).symm.trans
          ((congrArg (rename i (R := ℝ)) e).trans (map_zero _))
      · simp only [poly, if_neg h]
        rfl
    · intro g x
      have eq : (shift g).comp (rename i) = (rename i).comp (shift (s g)) := by
        ext j
        simp [shift, s]
      exact DFunLike.congr_fun eq x
    · intro h
      refine ⟨Multiplicative.ofAdd (extend i h.toAdd 0), ?_⟩
      change Multiplicative.ofAdd (extend i h.toAdd 0 ∘ i) = h
      have he : extend i h.toAdd 0 ∘ i = h.toAdd := by
        funext j
        exact i.injective.extend_apply _ _ _
      rw [he]
      rfl
