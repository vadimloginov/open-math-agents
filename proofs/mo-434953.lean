import OMAStatements.S_mo_434953
import Mathlib

-- Problem: mo-434953
-- Upstream: https://mathoverflow.net/questions/434953
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_434953
open OMA.S_mo_434953

instance (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩
instance (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add x)
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {A B : AbGroup} {R : RealWithInt}

def hom (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

lemma submap (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (abSub x y) = abSub (f.toFun x) (f.toFun y) :=
  map_sub (hom f) x y

lemma swapSub (a b c d : A.Carrier) (h : abSub a b = abSub c d) : abSub a c = abSub b d := by
  change a - b = c - d at h
  change a - c = b - d
  rw [← sub_sub_cancel a b, h]
  abel

lemma same (D : SphereBundleData R) (x y : D.C2n1S.Carrier)
    (hx : D.d1S.toFun x = D.C2n2S.zero) (hy : D.d1S.toFun y = D.C2n2S.zero)
    (hp : D.pi1.toFun x = D.pi1.toFun y) :
    abSub (D.Q.toFun x) (R.iota.toFun (D.u.toFun x)) =
    abSub (D.Q.toFun y) (R.iota.toFun (D.u.toFun y)) := by
  have h := D.fiber_norm (abSub x y)
    (by rw [submap, hx, hy]; exact sub_self _)
    (by rw [submap, hp]; exact sub_self _)
  rw [submap, submap, submap] at h
  exact swapSub _ _ _ _ h

lemma boundary (D : SphereBundleData R) (w : D.C2nM.Carrier) :
    (liftT1 D).toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (R.iota.toFun (D.e.toFun w)) := by
  obtain ⟨t, rfl⟩ := D.pi2_surj w
  rw [← D.dQ_eq_piP, ← D.du_eq_pie]
  exact same D _ _ (D.s1_cycle _ (D.dM_sq _)) (D.dS_sq t)
    ((D.pi1_s1 _).trans (D.pi_comm2 t).symm)

lemma raw (D : SphereBundleData R) (z : D.C2n1M.Carrier) (y : D.C2n1S.Carrier)
    (w : D.C2nM.Carrier) (hy : D.d1S.toFun y = D.C2n2S.zero)
    (hz : z = D.C2n1M.add (D.pi1.toFun y) (D.d2M.toFun w)) :
    ModInt R ((liftT1 D).toFun z) (csRaw D y w) := by
  obtain ⟨t, rfl⟩ := D.pi2_surj w
  let v := D.C2n1S.add y (D.d2S.toFun t)
  have hv : D.d1S.toFun v = D.C2n2S.zero := by
    unfold v
    rw [D.d1S.map_add, hy, D.dS_sq, D.C2n2S.zero_add]
  have hp : D.pi1.toFun v = z := by
    unfold v
    rw [D.pi1.map_add, D.pi_comm2, hz]
  have h := same D (D.s1.toFun z) v
    (D.s1_cycle _ (by rw [← hp, ← D.pi_comm1, hv]; exact map_zero (hom D.pi0)))
    hv ((D.pi1_s1 _).trans hp.symm)
  have q : csRaw D y (D.pi2.toFun t) = D.Q.toFun v := by
    unfold csRaw v
    rw [D.Q.map_add, D.dQ_eq_piP]
  refine ⟨abSub intGroup.zero (D.u.toFun v), ?_⟩
  simp only [liftT1, h, q, submap]
  rw [show R.iota.toFun intGroup.zero = R.R.zero from map_zero (hom R.iota)]
  change (_ - _) - _ = (0 : R.R.Carrier) - _
  abel

lemma common {a b c : R.R.Carrier} (h : ModInt R a b) (g : ModInt R a c) :
    ModInt R b c := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := g
  refine ⟨abSub (A := intGroup) n m, ?_⟩
  erw [submap R.iota, ← hm, ← hn]
  change b - c = (a - c) - (a - b)
  abel

lemma independent (D : SphereBundleData R) (T : AbHom D.C2n1M R.R)
    (c : AbHom D.C2nM intGroup) (f : D.C2n1M.Carrier → intGroup.Carrier)
    (hf : ∀ z, D.d1M.toFun z = D.C2n2M.zero →
      abSub (T.toFun z) ((liftT1 D).toFun z) = R.iota.toFun (f z))
    (ht : ∀ w, T.toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (R.iota.toFun (c.toFun w))) :
    IntCohomologous D.d2M c D.e := by
  let k := fun x => abSub (intGroup.zero) (f (D.cycleRetract.toFun x))
  have hk (x) : R.iota.toFun (k x) =
      abSub ((liftT1 D).toFun (D.cycleRetract.toFun x)) (T.toFun (D.cycleRetract.toFun x)) := by
    unfold k
    erw [submap R.iota, ← hf _ (D.retract_cycle _),
      show R.iota.toFun intGroup.zero = R.R.zero from map_zero (hom R.iota)]
    change (0 : R.R.Carrier) - (_ - _) = _ - _
    abel
  have ha (x y) : k (D.C2n1M.add x y) = intGroup.add (k x) (k y) := by
    apply R.iota_inj
    rw [R.iota.map_add, hk, hk, hk, D.cycleRetract.map_add, T.map_add, (liftT1 D).map_add]
    exact add_sub_add_comm _ _ _ _
  refine ⟨⟨k, ha⟩, fun w => ?_⟩
  apply R.iota_inj
  change _ = R.iota.toFun (k _)
  rw [submap, hk, D.retract_id_on_cycle _ (D.dM_sq _), boundary, ht]
  change (_ : R.R.Carrier) - _ = (_ - _) - (_ - _)
  abel

def twice : AbHom intGroup intGroup where
  toFun x := intGroup.add x x
  map_add x y := by
    change (x + y) + (x + y) = (x + x) + (y + y)
    abel

def coeff : RealWithInt where
  R := intGroup
  iota := twice
  iota_inj m n h := by
    change m + m = n + n at h
    omega

def ident : AbHom intGroup intGroup := ⟨id, fun _ _ => rfl⟩
def nullHom : AbHom intGroup intGroup := ⟨fun _ => intGroup.zero, fun _ _ => rfl⟩

def model : SphereBundleData coeff where
  C2nM := intGroup
  C2n1M := intGroup
  C2n2M := intGroup
  d2M := ident
  d1M := nullHom
  dM_sq _ := rfl
  C2nS := intGroup
  C2n1S := intGroup
  C2n2S := intGroup
  d2S := ident
  d1S := nullHom
  dS_sq _ := rfl
  pi2 := ident
  pi1 := ident
  pi0 := ident
  pi_comm2 _ := rfl
  pi_comm1 _ := rfl
  Q := ident
  P := ident
  dQ_eq_piP _ := rfl
  u := ident
  e := ident
  du_eq_pie _ := rfl
  fiber_norm v _ h := by
    change v = intGroup.zero at h
    rw [h]
    rfl
  s1 := ident
  pi1_s1 _ := rfl
  s1_cycle _ _ := rfl
  pi2_surj w := ⟨w, rfl⟩
  cycleRetract := ident
  retract_cycle _ := rfl
  retract_id_on_cycle _ _ := rfl

end OMA.Aux_mo_434953
open OMA.S_mo_434953 OMA.Aux_mo_434953

theorem OMA.solution : type_of% @OMA.S_mo_434953.main := by
  constructor
  · intro R D
    have h0 (w) : (liftT0 D).toFun (D.d2M.toFun w) =
        abSub (D.P.toFun w) (R.iota.toFun ((cocycleC0 D).toFun w)) := by
      have h := boundary D w
      simp only [liftT1] at h
      simp only [liftT0, cocycleC0, submap]
      change (_ : R.R.Carrier) - _ = _ - _ at h
      change (_ : R.R.Carrier) = _ - (_ - _)
      rw [← sub_add_cancel (D.Q.toFun _) (R.iota.toFun (D.u.toFun (D.s1.toFun (D.d2M.toFun w)))), h]
      abel
    refine ⟨?_, ?_, ⟨fun z y w _ => raw D z y w, boundary D⟩,
      ⟨?_, h0, ?_⟩, independent D⟩
    · intro z hz
      refine ⟨D.s1.toFun z, D.C2nM.zero, D.s1_cycle z hz, ?_⟩
      rw [D.pi1_s1, show D.d2M.toFun D.C2nM.zero = D.C2n1M.zero from map_zero (hom D.d2M)]
      exact (add_zero z).symm
    · intro z a b w v ha hb hw hv
      exact common (raw D z a w ha hw) (raw D z b v hb hv)
    · intro z y w _ hy hz
      apply common _ (raw D z y w hy hz)
      refine ⟨abSub intGroup.zero (D.u.toFun (D.s1.toFun z)), ?_⟩
      rw [submap, show R.iota.toFun intGroup.zero = R.R.zero from map_zero (hom R.iota)]
      simp only [liftT1, liftT0]
      change (_ - _) - _ = (0 : R.R.Carrier) - _
      abel
    · apply independent D (liftT0 D) _ (fun z => D.u.toFun (D.s1.toFun z)) _ h0
      intro z _
      exact sub_sub_cancel _ _
  · refine ⟨coeff, model, (1 : Int), (1 : Int), Int.one_ne_zero, rfl, ?_⟩
    rintro ⟨k, hk⟩
    change (1 : Int) = k + k at hk
    omega
