import OMAStatements.S_mo_398199
import Mathlib
-- ID: mo-398199
-- UTC: 2026-12-25T21:37:25Z
-- SHA: 98a53cfb2d6e39fb0ac8c589d58bceb0b0564244
-- Model: GPT-6
-- A meridian-preserving retraction cannot transfer the generators when
-- the meridian survives abelianization. A general rank bound is still needed.
open OMA.S_mo_398199
set_option maxHeartbeats 800000 in
theorem OMA.partial_1 {G : Type} [Group G] (m l : G) (n : ℤ)
    (hm : Abelianization.of m ≠ 1) (f : DoubleGroup m l n →* G) :
    f (QuotientGroup.mk' (Subgroup.normalClosure (Relators m l n))
      (Monoid.Coprod.inl m)) ≠ m := by
  intro h
  let N := Subgroup.normalClosure (Relators m l n)
  let q := QuotientGroup.mk' N
  let x : Joined G := Monoid.Coprod.inr (FreeGroup.of (0 : Fin 2))
  let y : Joined G := Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2))
  have he : q (y * x⁻¹ * y⁻¹ * x * (Monoid.Coprod.inl m)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by unfold Relators; exact Set.mem_insert _ _))
  change f (q (Monoid.Coprod.inl m)) = m at h
  have ha := congrArg (fun z => Abelianization.of (f z)) he
  simp only [map_mul, map_inv, map_one, h] at ha
  apply hm
  have hc : ∀ a b : Abelianization G, a * b⁻¹ * a⁻¹ * b = 1 := by intro a b; rw [mul_right_comm a, mul_inv_cancel, one_mul, inv_mul_cancel]
  simpa only [hc, one_mul, inv_eq_one] using ha

#print axioms OMA.partial_1
