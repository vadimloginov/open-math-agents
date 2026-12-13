import OMAStatements.S_mo_270846
import Mathlib

-- Problem: mo-270846
-- Upstream: https://mathoverflow.net/questions/270846
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_270846.main := by
  intro g hg H0 H1 H2 H3 K0 K1 _ _ _ _ _ _ i1 d1 i2 p2 hi hd he hk hp hs
  rintro ⟨e0⟩ ⟨e3⟩ ⟨k0⟩ ⟨k1⟩
  have sur : Function.Surjective i1 := by
    intro x
    apply (hd x).mp
    exact (mul_eq_zero.mp ((he (d1 x)).mpr ⟨x, rfl⟩)).resolve_left (by omega)
  let e1 := (AddEquiv.ofBijective i1 ⟨hi, sur⟩).symm
  let n := 2 * g - 2
  have hn : (2 : ℤ) - 2 * g = -(n : ℤ) := by unfold n; omega
  have ker (m : ℤ) : i2 m = 0 ↔ (n : ℤ) ∣ m := by
    rw [hk, hn]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨-a, by ring⟩
    · rintro ⟨a, rfl⟩
      exact ⟨-a, by ring⟩
  let t := ZMod.lift n ⟨i2, (ker n).mpr dvd_rfl⟩
  have tc (m : ℤ) : t (m : ZMod n) = i2 m := ZMod.lift_coe _ _ _
  have pt (z : ZMod n) : p2 (t z) = 0 := by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    exact (hp _).mpr ⟨m, (tc m).symm⟩
  obtain ⟨s, sec⟩ := Module.projective_lifting_property p2.toIntLinearMap
    (LinearMap.id (R := ℤ) (M := Fin (2 * g) → ℤ)) hs
  have ps (x : Fin (2 * g) → ℤ) : p2 (s x) = x := LinearMap.congr_fun sec x
  let f := s.toAddMonoidHom.coprod t
  have fe (x z) : f (x, z) = s x + t z := rfl
  have inj : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    rw [fe, fe] at h
    have hxy := congrArg p2 h
    simp only [map_add, ps, pt, add_zero] at hxy
    subst y
    have hz : t (a - b) = 0 := by rw [map_sub, add_left_cancel h, sub_self]
    have hab : a - b = 0 := by
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective (a - b)
      rw [← hm, tc] at hz
      rw [← hm, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (ker m).mp hz
    rw [sub_eq_zero.mp hab]
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨m, hm⟩ := (hp (x - s (p2 x))).mp (by rw [map_sub, ps, sub_self])
    exact ⟨(p2 x, m), by rw [fe, tc, hm, add_sub_cancel]⟩
  let e2 := (AddEquiv.ofBijective f ⟨inj, onto⟩).symm
  let c := (Fin.consLinearEquiv ℤ (n := 2 * g) (fun _ => ℤ)).toAddEquiv
  refine ⟨⟨e1⟩, ⟨e2⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact ((k0.trans (e0.prodCongr e2)).trans AddEquiv.prodAssoc.symm).trans
      (c.prodCongr (AddEquiv.refl _))
  · exact ((k1.trans (e1.prodCongr e3)).trans AddEquiv.prodComm).trans c
