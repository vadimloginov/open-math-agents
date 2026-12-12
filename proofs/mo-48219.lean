import OMAStatements.S_mo_48219
import Mathlib

-- Problem: mo-48219
-- Upstream: https://mathoverflow.net/questions/48219
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_48219

lemma invProd {k : Type} [CommRing k] {x y u v w : k}
    (hx : x * u = 1) (hy : y * v = 1) (hw : x * y * w = 1) :
    w = u * v := by
  calc
    w = (x * u) * (y * v) * w := by rw [hx, hy, one_mul, one_mul]
    _ = (x * y * w) * (u * v) := by ac_rfl
    _ = u * v := by rw [hw, one_mul]

end OMA.Aux_mo_48219

open OMA.S_mo_48219 OMA.Aux_mo_48219

theorem OMA.solution : type_of% @OMA.S_mo_48219.main := by
  intro k Γ L _ _ _ _ H ε br he hl
  obtain ⟨el, er, es⟩ := he
  obtain ⟨hg, _, _, bl, brs, grade, skew, jac⟩ := hl
  have ez (a : Γ) : ε 0 a = 1 := by
    calc
      ε 0 a = ε 0 a * (ε 0 a * ε a 0) := by rw [es, mul_one]
      _ = 1 := by rw [← mul_assoc, ← el, zero_add, es]
  have symmTw (s t : Γ → Γ → k) (hi : ∀ a b, s a b * t a b = 1) (a b : Γ) :
      twistedFactor ε s t a b * twistedFactor ε s t b a = 1 := by
    unfold twistedFactor
    calc
      _ = (ε a b * ε b a) * (s a b * t a b) * (s b a * t b a) := by ac_rfl
      _ = 1 := by rw [es, hi, hi, one_mul, one_mul]
  refine ⟨⟨?_, fun a => es a a, ?_⟩, ?_, ?_, ?_⟩
  · intro a
    exact ⟨ez a, by simpa only [ez, mul_one] using es a 0⟩
  · intro a b
    rw [el, er, er]
    calc
      _ = (ε a a * ε b b) * (ε a b * ε b a) := by ac_rfl
      _ = _ := by rw [es, mul_one]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      simpa using grade 0 0 x y hx hy
    · intro x y hx hy
      simpa only [ez, one_smul] using skew 0 0 x y hx hy
    · intro x y z hx hy _
      simpa only [ez, one_smul] using jac 0 0 x y z hx hy
    · intro a x v hx hv
      simpa using grade 0 a x v hx hv
    · intro a x y v hx hy _
      rw [jac 0 0 x y v hx hy, ez, one_smul, add_sub_cancel_right]
    · intro a b x u v hx hu _
      simpa only [ez, one_smul] using jac 0 a x u v hx hu
  · rintro s t ⟨hi, hc⟩
    refine ⟨?_, symmTw s t hi, ?_, ?_, ?_, ?_⟩
    · intro a
      unfold twistedFactor
      rw [mul_assoc, hi, mul_one]
    · intro a b x y hx hy
      exact hg.2.2 _ _ _ (grade a b x y hx hy)
    · intro a b x y hx hy
      unfold twistedBr twistedFactor
      rw [skew a b x y hx hy, smul_neg, smul_smul, smul_smul,
        mul_assoc (ε a b * s a b), mul_comm (t b a), hi, mul_one, mul_comm (s a b)]
    · intro a b c x y z hx hy _
      have coeff : ε a b * s a b * t b a * (s b (a + c) * s a c) =
          s a (b + c) * s b c * ε a b := by
        rw [← hc b a c, add_comm b a, ← hc a b c]
        calc
          _ = s a b * s (a + b) c * ε a b * (s b a * t b a) := by ac_rfl
          _ = _ := by rw [hi, mul_one]
      unfold twistedBr twistedFactor
      rw [brs, bl, brs, smul_smul, smul_smul, smul_smul (s b (a + c)),
        smul_smul, coeff, jac a b x y z hx hy, smul_add, smul_smul,
        ← hc a b c, mul_comm (s (a + b) c)]
    · intro h a x v
      unfold twistedBr
      rw [h, one_smul]
  · intro s t sl sr hi
    refine ⟨⟨hi, ?_⟩, ?_, ?_, symmTw s t hi⟩
    · intro a b c
      rw [sl, sr, mul_assoc]
    · intro a b c
      have h := hi c (a + b)
      rw [sr] at h
      unfold twistedFactor
      rw [el, sl, invProd (hi c a) (hi c b) h]
      ac_rfl
    · intro a b c
      have h := hi (b + c) a
      rw [sl] at h
      unfold twistedFactor
      rw [er, sr, invProd (hi b a) (hi c a) h]
      ac_rfl
