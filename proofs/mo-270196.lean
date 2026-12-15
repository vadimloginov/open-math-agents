import OMAStatements.S_mo_270196
import Mathlib

-- Problem: mo-270196
-- Upstream: https://mathoverflow.net/questions/270196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_270196
open OMA.S_mo_270196

variable {n : ℕ} (A : PoincareDualityData n) {j k : ℕ}

lemma twist (h : j + (k + 1) = n) (h' : (j + 1) + k = n) (u : A.H_2_coh k) :
    A.sq1H j (A.pd h' u) =
      A.pd h (A.sq1 k u + A.cup (Nat.add_comm 1 k) A.w1 u) := by
  have hn : j + k + 1 = n := by omega
  subst hn
  have h : j + (k + 1) = j + k + 1 := rfl
  apply A.kronecker_nondeg
  intro v
  have hw := A.wu_formula (m := j + k) rfl (A.cup rfl v u)
  change A.evalFund (A.redC _ (A.bockC _ (A.cup rfl v u))) = _ at hw
  rw [A.cartan_sq1 v u, map_add] at hw
  have ha := A.cup_assoc (Nat.add_comm 1 j) h' (rfl : j + k = j + k)
    (by omega : 1 + (j + k) = j + k + 1) A.w1 v u
  rw [← ha, A.cup_comm (Nat.add_comm 1 j) rfl,
    A.cup_assoc rfl h' (Nat.add_comm 1 k) h v A.w1 u] at hw
  unfold PoincareDualityData.sq1H PoincareDualityData.sq1
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, A.kronecker_bock,
    A.kronecker_pd, A.kronecker_pd, map_add, map_add, ← hw, add_left_comm,
    ← map_add, A.two_H2coh, map_zero, add_zero]

lemma reduced (h : j + (k + 1) = n) (h' : (j + 1) + k = n) (x : A.H_Z_coh k) :
    A.redH j (A.bockH j (A.pd h' (A.redC k x))) =
      A.pd h (A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x)) := by
  have t := twist A h h' (A.redC k x)
  have hz : A.sq1 k (A.redC k x) = 0 := by
    change A.redC _ (A.bockC _ _) = 0
    rw [(A.exact_red_bockC k _).mpr ⟨x, rfl⟩, map_zero]
  rw [hz, zero_add] at t
  exact t

lemma necessary (h' : (j + 1) + k = n) (d : AlmostPoincareDuality A (j + 1) k h')
    (x : A.H_Z_coh k) : A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0 := by
  have h : j + (k + 1) = n := by omega
  obtain ⟨a, ha⟩ := d x
  apply (A.pd h).injective
  rw [← reduced A h h', (A.exact_red_bockH j _).mpr ⟨a, ha.symm⟩, map_zero, map_zero]

end OMA.Aux_mo_270196

open OMA.S_mo_270196 OMA.Aux_mo_270196

theorem OMA.solution : type_of% @OMA.S_mo_270196.main := by
  refine ⟨fun _ A _ _ => twist A, fun _ A _ _ => necessary A, ?_, ?_, ?_, ?_, ?_⟩
  · intro n A j k h free x
    have hz := free _ ((A.exact_bock_twoH j _).mp ⟨A.pd h (A.redC k x), rfl⟩)
    obtain ⟨a, ha⟩ := (A.exact_red_bockH j _).mp hz
    exact ⟨a, ha.symm⟩
  · intro n A j k h free
    refine ⟨necessary A h, ?_⟩
    intro van x
    have hz := reduced A (by omega : j + (k + 1) = n) h x
    rw [van, map_zero] at hz
    obtain ⟨y, hy⟩ := (A.exact_two_redH j _).mp hz
    have ht := free y ((A.exact_bock_twoH j _).mp ⟨_, hy.symm⟩)
    obtain ⟨a, ha⟩ := (A.exact_red_bockH j _).mp (hy.symm.trans ht)
    exact ⟨a, ha.symm⟩
  · exact fun _ _ _ _ _ D hd x => ⟨D x, (hd x).symm⟩
  · intro n A j h d
    obtain ⟨x, hx⟩ := A.unit0_lift
    have ht := necessary A h d x
    rwa [hx, A.cup_w1_unit0] at ht
  · intro m _
    refine ⟨?_, ?_, ?_⟩
    · intro k x
      unfold rpBoundary
      split_ifs <;> omega
    · intro k x
      unfold rpCoboundary rpBoundary
      split_ifs <;> omega
    · intro k hk
      constructor
      · intro lift
        by_contra bad
        have hc : rpCoboundary m k 1 = 0 := by
          unfold rpCoboundary rpBoundary
          rw [if_neg (by omega)]
        obtain ⟨a, ha⟩ := lift (Quotient.mk _ ⟨1, hc⟩)
        obtain ⟨y, rfl⟩ := Quotient.exists_rep a
        have hy := y.property
        unfold rpBoundary at hy
        rw [if_pos (by omega)] at hy
        have he : y.val = 0 := by omega
        change ((1 : ℤ) : ZMod 2) = (y.val : ZMod 2) at ha
        simp only [he, Int.cast_one, Int.cast_zero] at ha
        exact (by decide : (1 : ZMod 2) ≠ 0) ha
      · intro good x
        obtain ⟨y, rfl⟩ := Quotient.exists_rep x
        have hb : rpBoundary m (2 * m - k) y.val = 0 := by
          unfold rpBoundary
          rw [if_neg (by omega)]
        exact ⟨Quotient.mk _ ⟨y.val, hb⟩, rfl⟩
