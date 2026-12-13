import OMAStatements.S_mo_77614
import Mathlib

-- Problem: mo-77614
-- Upstream: https://mathoverflow.net/questions/77614
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_77614
open OMA.S_mo_77614

lemma scale {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R) :
    (BinQuad.act M Q).disc = (M.det * M.det) * Q.disc := by
  simp only [BinQuad.disc, BinQuad.act, Mat2.det]
  ring

lemma bound (x : ℤ) (h : x ≠ 0) : 1 ≤ x * x := by
  have := mul_self_pos.mpr h
  omega

lemma noOne (x y : ℤ) : 3 * (x * x) + 2 * (x * y) + 4 * (y * y) ≠ 1 := by
  intro e
  by_cases hx : x = 0
  · subst x
    simp at e
    omega
  · nlinarith [bound x hx, sq_nonneg (x + y), sq_nonneg y]

lemma noThree (x y : ℤ) : x * x + 11 * (y * y) ≠ 3 := by
  intro e
  by_cases hy : y = 0
  · subst y
    simp at e
    obtain ⟨hl, hr⟩ : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
    interval_cases x <;> norm_num at e
  · nlinarith [bound y hy, sq_nonneg x]

end OMA.Aux_mo_77614

open OMA.S_mo_77614 OMA.Aux_mo_77614

theorem OMA.solution : type_of% @OMA.S_mo_77614.main := by
  refine ⟨@scale, ?_, ?_, ?_, ?_, ?_⟩
  · rintro R _ Q _ ⟨M, h, rfl⟩
    rw [scale, h, one_mul]
  · intro Q
    unfold BinQuad.disc
    have hb : Q.b = 2 * (Q.b / 2) ∨ Q.b = 2 * (Q.b / 2) + 1 := by omega
    rcases hb with h | h
    · left
      rw [h, show 2 * (Q.b / 2) * (2 * (Q.b / 2)) - 4 * Q.a * Q.c =
        4 * ((Q.b / 2)^2 - Q.a * Q.c) by ring]
      omega
    · right
      rw [h, show (2 * (Q.b / 2) + 1) * (2 * (Q.b / 2) + 1) - 4 * Q.a * Q.c =
        4 * ((Q.b / 2)^2 + Q.b / 2 - Q.a * Q.c) + 1 by ring]
      omega
  · intro R _ H u a b
    simp [hasseWitt, H.sym_mul_L, H.sym_one_L]
  · refine ⟨⟨1, 0, 11⟩, ⟨3, 2, 4⟩, ⟨3, -10, 3, 2⟩, 6, by decide, by decide,
      by decide, ?_, ⟨1, 0, by decide⟩, ?_, ?_⟩
    · intro u v
      simp only [BinQuad.eval]
      ring
    · rintro ⟨x, y, h⟩
      exact noOne x y h
    · rintro ⟨M, _, h⟩
      apply noThree M.m11 M.m21
      simpa [BinQuad.act] using congrArg BinQuad.a h
  · intro p hp n hn
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
    have hf : FiniteMultiplicity (p : ℤ) n :=
      Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne', hn⟩
    obtain ⟨u, hu, hnu⟩ := hf.exists_eq_pow_mul_and_not_dvd
    refine ⟨_, u, hu, hnu, ?_⟩
    intro k v hv hnv
    have hp0 : (p : ℤ) ≠ 0 := by omega
    have hk : multiplicity (p : ℤ) n = k := by
      apply multiplicity_eq_of_dvd_of_not_dvd ⟨v, hv⟩
      rintro ⟨w, hw⟩
      rw [pow_succ, mul_assoc] at hw
      exact hnv ⟨w, mul_left_cancel₀ (pow_ne_zero k hp0) (hv.symm.trans hw)⟩
    refine ⟨hk.symm, ?_⟩
    rw [hk] at hu
    exact mul_left_cancel₀ (pow_ne_zero k hp0) (hv.symm.trans hu)
