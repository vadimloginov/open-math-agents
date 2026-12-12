import OMAStatements.S_mo_270587
import Mathlib

-- Problem: mo-270587
-- Upstream: https://mathoverflow.net/questions/270587
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_270587.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n hn x
    exact ⟨x / n, mul_div_cancel₀ x (by exact_mod_cast hn)⟩
  · constructor
    · intro a b h
      funext k
      exact congrFun h (k + 1)
    · rintro ⟨q, h⟩
      exact (zero_ne_one : (0 : ℚ) ≠ 1) (congrFun h 0)
  · intro K L M Z H _ _ _ _ _ f g i u p hi hg inj _ sur hz ker
    constructor
    · intro h
      obtain ⟨z, rfl⟩ := sur h
      exact ⟨i z, hg z, z, rfl, rfl⟩
    · rintro _ _ a b rfl rfl
      rw [← map_sub, ← sub_eq_zero, ← map_sub]
      constructor
      · intro h
        obtain ⟨x, hx⟩ := ker _ h
        exact ⟨x, by rw [← hx, hi]⟩
      · rintro ⟨x, hx⟩
        rw [inj _ _ (hx.trans (hi x).symm), hz]
  · intro Z J H _ _ _ i p c δ inj pi ker cp kc sc idel sdel
    have ii (k) (a b : Z k) (h : i k a = i k b) : a = b := by
      apply sub_eq_zero.mp
      apply inj k
      rw [map_sub, h, sub_self]
    have shift (m k : ℕ) : ∃ f : H 1 (k + m) →+ H (m + 1) k,
        (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y) := by
      induction m generalizing k with
      | zero => exact ⟨AddMonoidHom.id _, fun _ h => h, fun y => ⟨y, rfl⟩⟩
      | succ m ih =>
        rw [show k + (m + 1) = k + 1 + m by omega]
        obtain ⟨f, hf, sf⟩ := ih (k + 1)
        refine ⟨(δ (m + 1) k (by omega)).comp f, fun x h =>
          hf x (idel _ _ (by omega) _ h), ?_⟩
        intro y
        obtain ⟨z, rfl⟩ := sdel (m + 1) k (by omega) y
        obtain ⟨x, rfl⟩ := sf z
        exact ⟨x, rfl⟩
    refine ⟨?_, ⟨?_, ii 0, fun y h => ker 0 y (inj 1 _ h)⟩, shift, ?_⟩
    · intro k y
      simp only [AddMonoidHom.comp_apply, pi, map_zero]
    · intro x
      simp only [AddMonoidHom.comp_apply, pi, map_zero]
    · intro m
      have sm := shift m 0
      rw [zero_add] at sm
      obtain ⟨f, hf, sf⟩ := sm
      refine ⟨?_, f.comp (c m), ?_, ?_⟩
      · intro y
        constructor
        · exact fun h => ker _ y (inj _ _ h)
        · rintro ⟨z, rfl⟩
          simp only [AddMonoidHom.comp_apply, pi, map_zero]
      · intro h
        obtain ⟨y, rfl⟩ := sf h
        obtain ⟨z, rfl⟩ := sc m y
        exact ⟨z, rfl⟩
      · intro z
        constructor
        · intro h
          obtain ⟨x, rfl⟩ := kc m z (hf _ h)
          exact ⟨x, rfl⟩
        · rintro ⟨x, hx⟩
          rw [← ii _ (p m x) z hx, AddMonoidHom.comp_apply, cp, map_zero]
  · intro A₀ A₁ A₂ B₀ B₁ B₂ ZA ZB HA HB _ _ _ _ _ _ _ _ _ _
      a d b g u v w i p j q hu hv _ ca sa ka _ cb sb kb
    let R := fun x y => ∃ s t, v (i s) = j t ∧ p s = x ∧ q t = y
    have unique (x y x' y') (h : R x y) (h' : R x' y') : x = x' ↔ y = y' := by
      obtain ⟨s, t, e, rfl, rfl⟩ := h
      obtain ⟨s', t', e', rfl, rfl⟩ := h'
      have he : v (i (s - s')) = j (t - t') := by rw [map_sub, map_sub, e, e', map_sub]
      rw [← sub_eq_zero, ← map_sub, ka, ← sub_eq_zero (a := q t), ← map_sub, kb]
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨u z, by rw [← hu, hz, he]⟩
      · rintro ⟨z, hz⟩
        obtain ⟨r, rfl⟩ := u.surjective z
        exact ⟨r, v.injective (by rw [hu, hz, he])⟩
    refine ⟨R, ?_, ?_, ⟨0, 0, by simp, map_zero p, map_zero q⟩, ?_⟩
    · intro x
      obtain ⟨s, rfl⟩ := sa x
      obtain ⟨t, ht⟩ := (cb (v (i s))).mp (by
        rw [← hv, (ca _).mpr ⟨s, rfl⟩, map_zero])
      have h : R (p s) (q t) := ⟨s, t, ht.symm, rfl, rfl⟩
      exact ⟨_, h, fun y hy => (unique _ _ _ _ hy h).mp rfl⟩
    · intro y
      obtain ⟨t, rfl⟩ := sb y
      obtain ⟨r, hr⟩ := v.surjective (j t)
      obtain ⟨s, rfl⟩ := (ca r).mp (w.injective (by
        rw [hv, hr, (cb _).mpr ⟨t, rfl⟩, map_zero]))
      have h : R (p s) (q t) := ⟨s, t, hr, rfl, rfl⟩
      exact ⟨_, h, fun x hx => (unique _ _ _ _ hx h).mpr rfl⟩
    · rintro _ _ _ _ ⟨s, t, e, rfl, rfl⟩ ⟨s', t', e', rfl, rfl⟩
      exact ⟨s + s', t + t', by rw [map_add, map_add, e, e', map_add],
        map_add p _ _, map_add q _ _⟩
