import OMAStatements.S_mo_229455
import Mathlib

-- Problem: mo-229455
-- Upstream: https://mathoverflow.net/questions/229455
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_229455
open OMA.S_mo_229455

lemma compareClasses (K : Bicomplex) (k l : K.obj 0 1) (a b : K.obj 1 0)
    (ha : IsTransgressionLift K k a) (hb : IsTransgressionLift K l b)
    (h : InE2_01_Eq K k l) :
    InE2_20_Eq K (K.dh 1 0 a) (K.dh 1 0 b) := by
  let := K.inst
  obtain ⟨s, hs⟩ := h
  refine ⟨a - b + K.dh 0 0 s, ?_, ?_⟩
  · rw [map_add, map_sub, ha.2, hb.2, K.comm 0 0, ← hs, map_sub]
    abel
  · rw [map_add, map_sub, K.dh_sq 0 0]
    exact (add_zero _).symm

end OMA.Aux_mo_229455

open OMA.S_mo_229455 OMA.Aux_mo_229455

theorem OMA.solution : type_of% @OMA.S_mo_229455.main := by
  intro E K L
  let := K.inst
  let := E.X.inst
  let := E.Y.inst
  let := E.Z.inst
  let := E.W.inst
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz⟩ := E.delta_surj 0 w
    obtain ⟨y, hy⟩ := E.exact_Z 1 (E.Z.d 0 z) (by rw [E.delta.comm 0, hz, hw])
    obtain ⟨x, hx⟩ := E.exact_Y 2 (E.Y.d 1 y) (by rw [E.v.comm 1, hy, E.Z.d_comp 0])
    refine ⟨z, y, x, ⟨hz, hy, hx⟩, E.u_inj 3 _ ?_⟩
    rw [E.u.comm 2, hx, E.Y.d_comp 1]
  · rintro w z y x z' y' x' ⟨hz, hy, hx⟩ ⟨hz', hy', hx'⟩
    obtain ⟨t, ht⟩ := E.exact_Z 0 (z - z') (by rw [map_sub, hz, hz']; exact sub_self _)
    obtain ⟨s, hs⟩ := E.exact_Y 1 (y - y' - E.Y.d 0 t) (by
      rw [map_sub, map_sub, hy, hy', E.v.comm 0, ht, map_sub]; exact sub_self _)
    refine ⟨s, sub_eq_zero.mp (E.u_inj 2 _ ?_)⟩
    rw [map_sub, map_sub, hx, hx', E.u.comm 1, hs, map_sub, map_sub,
      E.Y.d_comp 0]
    exact sub_eq_zero.mpr (sub_zero _).symm
  · intro k a l b ha hb h
    refine ⟨?_, K.dh_sq 1 0 a, compareClasses K k l a b ha hb h⟩
    rw [K.comm 1 0, ha.2, map_neg, K.dh_sq 0 1]
    exact neg_zero
  · rintro w z y x ⟨_, hy, hx⟩
    have ht : IsTransgressionLift K (L.b 0 z) (-(L.a 1 y)) := by
      refine ⟨L.b_dv 0 z, ?_⟩
      rw [map_neg, L.dv_a, hy, L.b_dh 0]
    have he : K.dh 1 0 (-(L.a 1 y)) = -(L.iota 2 x) := by
      rw [map_neg, ← L.a_dh 1, ← hx, L.a_u]
    refine ⟨ht, he, ?_⟩
    intro k a ha h
    rw [← he]
    exact compareClasses K k _ a _ ha ht h
