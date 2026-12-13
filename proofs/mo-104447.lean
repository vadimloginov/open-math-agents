import OMAStatements.S_mo_104447
import Mathlib

-- Problem: mo-104447
-- Upstream: https://mathoverflow.net/questions/104447
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_104447.Aux

variable {R : CommRing}

theorem self_add_eq (M : RMod R) (a : M.carrier) (h : M.add a a = a) : a = M.zero := by
  have h1 := congrArg (fun u => M.add (M.neg a) u) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1

theorem add_zero' (M : RMod R) (a : M.carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

theorem add_neg' (M : RMod R) (a : M.carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem eq_neg_of_add (M : RMod R) (a b : M.carrier) (h : M.add a b = M.zero) : a = M.neg b := by
  have h1 := congrArg (fun u => M.add u (M.neg b)) h
  rw [M.add_assoc, add_neg', add_zero', M.zero_add] at h1
  exact h1

theorem hom_zero' (M N : RMod R) (g : M.carrier → N.carrier)
    (hg : ∀ x y, g (M.add x y) = N.add (g x) (g y)) : g M.zero = N.zero := by
  apply self_add_eq
  rw [← hg, M.zero_add]

theorem hom_neg' (M N : RMod R) (g : M.carrier → N.carrier)
    (hg : ∀ x y, g (M.add x y) = N.add (g x) (g y)) (x : M.carrier) : g (M.neg x) = N.neg (g x) := by
  apply eq_neg_of_add
  rw [← hg, M.add_left_neg, hom_zero' M N g hg]

theorem smul_zero' (M : RMod R) (r : R.carrier) : M.smul r M.zero = M.zero :=
  hom_zero' M M (M.smul r) (M.smul_add r)

theorem smul_neg' (M : RMod R) (r : R.carrier) (a : M.carrier) :
    M.smul r (M.neg a) = M.neg (M.smul r a) :=
  hom_neg' M M (M.smul r) (M.smul_add r) a

theorem neg_neg' (M : RMod R) (a : M.carrier) : M.neg (M.neg a) = a :=
  (eq_neg_of_add M a (M.neg a) (add_neg' M a)).symm

theorem neg_zero' (M : RMod R) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [add_zero'] at h
  exact h

theorem neg_add' (M : RMod R) (a b : M.carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  symm
  apply eq_neg_of_add
  rw [M.add_assoc, ← M.add_assoc (M.neg b), M.add_comm (M.neg b) a, M.add_assoc a,
    M.add_left_neg, add_zero', M.add_left_neg]

theorem neg_eq_zero' (M : RMod R) (a : M.carrier) (h : M.neg a = M.zero) : a = M.zero := by
  have h1 := congrArg M.neg h
  rw [neg_neg', neg_zero'] at h1
  exact h1

theorem rhom_zero {M N : RMod R} (φ : RModHom M N) : φ.toFun M.zero = N.zero :=
  hom_zero' M N φ.toFun φ.map_add

theorem rhom_neg {M N : RMod R} (φ : RModHom M N) (a : M.carrier) :
    φ.toFun (M.neg a) = N.neg (φ.toFun a) :=
  hom_neg' M N φ.toFun φ.map_add a

theorem radd_zero (a : R.carrier) : R.add a R.zero = a := add_zero' (ringRMod R) a

theorem rmul_zero (c : R.carrier) : R.mul c R.zero = R.zero := smul_zero' (ringRMod R) c

theorem rmul_one (a : R.carrier) : R.mul a R.one = a := by rw [R.mul_comm, R.one_mul]

theorem iim_add {I : Ideal R} {M : RMod R} {a b : M.carrier} (ha : InIdealMul I M a)
    (hb : InIdealMul I M b) : InIdealMul I M (M.add a b) := by
  induction ha with
  | zero => rw [M.zero_add]; exact hb
  | smul_add r hr m y _ ih => rw [M.add_assoc]; exact InIdealMul.smul_add r hr m _ ih

theorem iim_single {I : Ideal R} {M : RMod R} {r : R.carrier} (hr : I.mem r) (m : M.carrier) :
    InIdealMul I M (M.smul r m) := by
  have h := InIdealMul.smul_add r hr m M.zero (InIdealMul.zero (I := I) (M := M))
  rw [add_zero'] at h
  exact h

theorem iim_hom {I : Ideal R} {M N : RMod R} (g : M.carrier → N.carrier)
    (hg : ∀ x y, g (M.add x y) = N.add (g x) (g y)) (hs : ∀ r x, g (M.smul r x) = N.smul r (g x))
    {a : M.carrier} (ha : InIdealMul I M a) : InIdealMul I N (g a) := by
  induction ha with
  | zero => rw [hom_zero' M N g hg]; exact InIdealMul.zero
  | smul_add r hr m y _ ih => rw [hg, hs]; exact InIdealMul.smul_add r hr (g m) _ ih

theorem iim_neg {I : Ideal R} {M : RMod R} {a : M.carrier} (ha : InIdealMul I M a) :
    InIdealMul I M (M.neg a) :=
  iim_hom M.neg (neg_add' M) (fun r x => (smul_neg' M r x).symm) ha

theorem iim_fst {I : Ideal R} {M N : RMod R} {p : (prodRMod M N).carrier}
    (h : InIdealMul I (prodRMod M N) p) : InIdealMul I M p.1 := by
  induction h with
  | zero => exact InIdealMul.zero
  | smul_add r hr m y _ ih => exact InIdealMul.smul_add r hr m.1 y.1 ih

theorem iim_inl {I : Ideal R} {M N : RMod R} {a : M.carrier} (h : InIdealMul I M a) :
    InIdealMul I (prodRMod M N) ((a, N.zero) : M.carrier × N.carrier) := by
  induction h with
  | zero => exact InIdealMul.zero
  | smul_add r hr m y _ ih =>
    have h2 := InIdealMul.smul_add (M := prodRMod M N) r hr ((m, N.zero) : M.carrier × N.carrier) _ ih
    have e : (prodRMod M N).add ((prodRMod M N).smul r ((m, N.zero) : M.carrier × N.carrier))
        ((y, N.zero) : M.carrier × N.carrier) = ((M.add (M.smul r m) y, N.zero) : M.carrier × N.carrier) := by
      show ((M.add (M.smul r m) y, N.add (N.smul r N.zero) N.zero) : M.carrier × N.carrier) = _
      rw [smul_zero', N.zero_add]
    rw [e] at h2
    exact h2

theorem iim_inr {I : Ideal R} {M N : RMod R} {b : N.carrier} (h : InIdealMul I N b) :
    InIdealMul I (prodRMod M N) ((M.zero, b) : M.carrier × N.carrier) := by
  induction h with
  | zero => exact InIdealMul.zero
  | smul_add r hr m y _ ih =>
    have h2 := InIdealMul.smul_add (M := prodRMod M N) r hr ((M.zero, m) : M.carrier × N.carrier) _ ih
    have e : (prodRMod M N).add ((prodRMod M N).smul r ((M.zero, m) : M.carrier × N.carrier))
        ((M.zero, y) : M.carrier × N.carrier) = ((M.zero, N.add (N.smul r m) y) : M.carrier × N.carrier) := by
      show ((M.add (M.smul r M.zero) M.zero, N.add (N.smul r m) y) : M.carrier × N.carrier) = _
      rw [smul_zero', M.zero_add]
    rw [e] at h2
    exact h2

theorem iim_pair {I : Ideal R} {M N : RMod R} {a : M.carrier} {b : N.carrier}
    (ha : InIdealMul I M a) (hb : InIdealMul I N b) :
    InIdealMul I (prodRMod M N) ((a, b) : M.carrier × N.carrier) := by
  have h := iim_add (iim_inl (N := N) ha) (iim_inr (M := M) hb)
  have e : (prodRMod M N).add ((a, N.zero) : M.carrier × N.carrier) ((M.zero, b) : M.carrier × N.carrier)
      = ((a, b) : M.carrier × N.carrier) := by
    show ((M.add a M.zero, N.add N.zero b) : M.carrier × N.carrier) = _
    rw [add_zero', N.zero_add]
  rw [e] at h
  exact h

theorem iim_ring {I : Ideal R} {x : (ringRMod R).carrier} (h : InIdealMul I (ringRMod R) x) : I.mem x := by
  induction h with
  | zero => exact I.zero_mem
  | smul_add r hr m y _ ih =>
    show I.mem (R.add (R.mul r m) y)
    have key : ∀ a : R.carrier, I.mem (R.mul r a) := fun a => by
      rw [R.mul_comm]
      exact I.mul_mem a hr
    exact I.add_mem (key m) ih

abbrev kRest {r : Nat} (f : Fin (r + 1) → R.carrier) : Fin r → R.carrier :=
  fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

abbrev kTop {r : Nat} (f : Fin (r + 1) → R.carrier) : R.carrier := f ⟨r, Nat.lt_succ_self r⟩

theorem ktr_add : ∀ {r : Nat} (f : Fin r → R.carrier) (x y : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (((koszulComplex f).deg 0).add x y) = R.add (koszulToRing f x) (koszulToRing f y)
  | 0, _, _, _ => rfl
  | _ + 1, f, x, y => ktr_add (kRest f) x y

theorem ktr_smul : ∀ {r : Nat} (f : Fin r → R.carrier) (c : R.carrier)
    (x : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (((koszulComplex f).deg 0).smul c x) = R.mul c (koszulToRing f x)
  | 0, _, _, _ => rfl
  | _ + 1, f, c, x => ktr_smul (kRest f) c x

theorem ktr_zero : ∀ {r : Nat} (f : Fin r → R.carrier),
    koszulToRing f ((koszulComplex f).deg 0).zero = R.zero
  | 0, _ => rfl
  | _ + 1, f => ktr_zero (kRest f)

theorem ktr_surj : ∀ {r : Nat} (f : Fin r → R.carrier) (a : R.carrier),
    ∃ x : ((koszulComplex f).deg 0).carrier, koszulToRing f x = a
  | 0, _, a => ⟨a, rfl⟩
  | _ + 1, f, a => ktr_surj (kRest f) a

theorem ktr_inj : ∀ {r : Nat} (f : Fin r → R.carrier) (x y : ((koszulComplex f).deg 0).carrier),
    koszulToRing f x = koszulToRing f y → x = y
  | 0, _, _, _, h => h
  | _ + 1, f, x, y, h => ktr_inj (kRest f) x y h

theorem ig_add {r : Nat} {f : Fin r → R.carrier} {a b : R.carrier} (ha : IdealGen f a)
    (hb : IdealGen f b) : IdealGen f (R.add a b) := by
  induction ha with
  | zero => rw [R.zero_add]; exact hb
  | smul_add i c x _ ih => rw [R.add_assoc]; exact IdealGen.smul_add i c _ ih

theorem ig_mul {r : Nat} {f : Fin r → R.carrier} (c : R.carrier) {a : R.carrier}
    (ha : IdealGen f a) : IdealGen f (R.mul c a) := by
  induction ha with
  | zero => rw [rmul_zero]; exact IdealGen.zero
  | smul_add i c' x _ ih => rw [R.left_distrib, ← R.mul_assoc]; exact IdealGen.smul_add i _ _ ih

theorem ig_gen {r : Nat} (f : Fin r → R.carrier) (i : Fin r) : IdealGen f (f i) := by
  have h := IdealGen.smul_add i R.one R.zero (IdealGen.zero (f := f))
  rw [R.one_mul, radd_zero] at h
  exact h

theorem ig_lift {r : Nat} (f : Fin (r + 1) → R.carrier) {a : R.carrier} (h : IdealGen (kRest f) a) :
    IdealGen f a := by
  induction h with
  | zero => exact IdealGen.zero
  | smul_add i c x _ ih => exact IdealGen.smul_add ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ c x ih

theorem img_succ {r : Nat} (f : Fin (r + 1) → R.carrier) (y : ((koszulComplex f).deg 1).carrier) :
    koszulToRing f (((koszulComplex f).d 0).toFun y) =
      R.add (koszulToRing (kRest f) (((koszulComplex (kRest f)).d 0).toFun y.1))
        (R.mul (kTop f) (koszulToRing (kRest f) y.2)) := by
  show koszulToRing (kRest f) (((koszulComplex (kRest f)).deg 0).add
    (((koszulComplex (kRest f)).d 0).toFun y.1) (((koszulComplex (kRest f)).deg 0).smul (kTop f) y.2)) = _
  rw [ktr_add, ktr_smul]

theorem img_sub : ∀ {r : Nat} (f : Fin r → R.carrier) (y : ((koszulComplex f).deg 1).carrier),
    IdealGen f (koszulToRing f (((koszulComplex f).d 0).toFun y))
  | 0, _, _ => IdealGen.zero
  | r + 1, f, y => by
    rw [img_succ]
    refine ig_add (ig_lift f (img_sub (kRest f) y.1)) ?_
    rw [R.mul_comm]
    exact ig_mul _ (ig_gen f ⟨r, Nat.lt_succ_self r⟩)

theorem img_gen : ∀ {r : Nat} (f : Fin r → R.carrier) (i : Fin r),
    ∃ y : ((koszulComplex f).deg 1).carrier, koszulToRing f (((koszulComplex f).d 0).toFun y) = f i
  | 0, _, i => i.elim0
  | r + 1, f, ⟨j, hj⟩ => by
    by_cases hlt : j < r
    · obtain ⟨y', hy'⟩ := img_gen (kRest f) ⟨j, hlt⟩
      refine ⟨((y', ((koszulComplex (kRest f)).deg 0).zero) :
        ((koszulComplex (kRest f)).deg (0 + 1)).carrier × ((koszulComplex (kRest f)).deg 0).carrier), ?_⟩
      refine (img_succ f _).trans ?_
      show R.add (koszulToRing (kRest f) (((koszulComplex (kRest f)).d 0).toFun y'))
        (R.mul (kTop f) (koszulToRing (kRest f) ((koszulComplex (kRest f)).deg 0).zero)) = kRest f ⟨j, hlt⟩
      rw [hy', ktr_zero, rmul_zero, radd_zero]
    · have heq : j = r := by omega
      obtain ⟨u, hu⟩ := ktr_surj (kRest f) R.one
      refine ⟨((((koszulComplex (kRest f)).deg (0 + 1)).zero, u) :
        ((koszulComplex (kRest f)).deg (0 + 1)).carrier × ((koszulComplex (kRest f)).deg 0).carrier), ?_⟩
      refine (img_succ f _).trans ?_
      show R.add (koszulToRing (kRest f) (((koszulComplex (kRest f)).d 0).toFun
          ((koszulComplex (kRest f)).deg (0 + 1)).zero))
        (R.mul (kTop f) (koszulToRing (kRest f) u)) = f ⟨j, hj⟩
      rw [rhom_zero, ktr_zero, hu, rmul_one, R.zero_add]
      subst heq
      rfl

theorem img_closed_add {r : Nat} (f : Fin r → R.carrier) {a b : R.carrier}
    (ha : ∃ y : ((koszulComplex f).deg 1).carrier, koszulToRing f (((koszulComplex f).d 0).toFun y) = a)
    (hb : ∃ y : ((koszulComplex f).deg 1).carrier, koszulToRing f (((koszulComplex f).d 0).toFun y) = b) :
    ∃ y : ((koszulComplex f).deg 1).carrier, koszulToRing f (((koszulComplex f).d 0).toFun y) = R.add a b := by
  obtain ⟨y1, h1⟩ := ha
  obtain ⟨y2, h2⟩ := hb
  exact ⟨((koszulComplex f).deg (0 + 1)).add y1 y2, by rw [((koszulComplex f).d 0).map_add, ktr_add, h1, h2]⟩

theorem img_closed_mul {r : Nat} (f : Fin r → R.carrier) (c : R.carrier) {a : R.carrier}
    (ha : ∃ y : ((koszulComplex f).deg 1).carrier, koszulToRing f (((koszulComplex f).d 0).toFun y) = a) :
    ∃ y : ((koszulComplex f).deg 1).carrier, koszulToRing f (((koszulComplex f).d 0).toFun y) = R.mul c a := by
  obtain ⟨y1, h1⟩ := ha
  exact ⟨((koszulComplex f).deg (0 + 1)).smul c y1, by rw [((koszulComplex f).d 0).map_smul, ktr_smul, h1]⟩

theorem img_iff {r : Nat} (f : Fin r → R.carrier) (x : R.carrier) :
    (∃ y : ((koszulComplex f).deg 1).carrier, koszulToRing f (((koszulComplex f).d 0).toFun y) = x) ↔
      IdealGen f x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact img_sub f y
  · intro h
    induction h with
    | zero => exact ⟨((koszulComplex f).deg (0 + 1)).zero, by rw [rhom_zero, ktr_zero]⟩
    | smul_add i c x _ ih => exact img_closed_add f (img_closed_mul f c (img_gen f i)) ih

theorem cone_acyclic (C : ChainComplex R) (f : R.carrier) (hC : IsAcyclicPositive C)
    (hreg : ∀ x : (C.deg 0).carrier, (∃ w : (C.deg (0 + 1)).carrier, (C.d 0).toFun w = (C.deg 0).smul f x) →
      ∃ w : (C.deg (0 + 1)).carrier, (C.d 0).toFun w = x) :
    IsAcyclicPositive (koszulStep C f) := by
  intro n x hx
  cases n with
  | zero =>
    have hx' : (C.deg 0).add ((C.d 0).toFun x.1) ((C.deg 0).smul f x.2) = (C.deg 0).zero := hx
    have h1 : (C.d 0).toFun ((C.deg (0 + 1)).neg x.1) = (C.deg 0).smul f x.2 := by
      rw [rhom_neg]
      symm
      apply eq_neg_of_add
      rw [(C.deg 0).add_comm]
      exact hx'
    obtain ⟨w, hw⟩ := hreg x.2 ⟨_, h1⟩
    have h2 : (C.d 0).toFun ((C.deg (0 + 1)).add x.1 ((C.deg (0 + 1)).smul f w)) = (C.deg 0).zero := by
      rw [(C.d 0).map_add, (C.d 0).map_smul, hw]
      exact hx'
    obtain ⟨y1, hy1⟩ := hC 0 _ h2
    refine ⟨((y1, (C.deg (0 + 1)).neg w) : (C.deg (0 + 2)).carrier × (C.deg (0 + 1)).carrier), ?_⟩
    show (((C.deg (0 + 1)).add ((C.d (0 + 1)).toFun y1) ((C.deg (0 + 1)).smul f ((C.deg (0 + 1)).neg w)),
      (C.deg 0).neg ((C.d 0).toFun ((C.deg (0 + 1)).neg w))) : (C.deg (0 + 1)).carrier × (C.deg 0).carrier) = x
    refine Prod.ext ?_ ?_
    · show (C.deg (0 + 1)).add ((C.d (0 + 1)).toFun y1) ((C.deg (0 + 1)).smul f ((C.deg (0 + 1)).neg w)) = x.1
      rw [hy1, (C.deg (0 + 1)).add_assoc, ← (C.deg (0 + 1)).smul_add, add_neg', smul_zero', add_zero']
    · show (C.deg 0).neg ((C.d 0).toFun ((C.deg (0 + 1)).neg w)) = x.2
      rw [rhom_neg, neg_neg', hw]
  | succ k =>
    have hx1 : (C.deg (k + 1)).add ((C.d (k + 1)).toFun x.1) ((C.deg (k + 1)).smul f x.2) =
        (C.deg (k + 1)).zero := congrArg Prod.fst hx
    have hx2 : (C.deg k).neg ((C.d k).toFun x.2) = (C.deg k).zero := congrArg Prod.snd hx
    obtain ⟨w, hw⟩ := hC k x.2 (neg_eq_zero' _ _ hx2)
    have h2 : (C.d (k + 1)).toFun ((C.deg (k + 1 + 1)).add x.1 ((C.deg (k + 1 + 1)).smul f w)) =
        (C.deg (k + 1)).zero := by
      rw [(C.d (k + 1)).map_add, (C.d (k + 1)).map_smul, hw]
      exact hx1
    obtain ⟨y1, hy1⟩ := hC (k + 1) _ h2
    refine ⟨((y1, (C.deg (k + 1 + 1)).neg w) : (C.deg (k + 1 + 2)).carrier × (C.deg (k + 1 + 1)).carrier), ?_⟩
    show (((C.deg (k + 1 + 1)).add ((C.d (k + 1 + 1)).toFun y1)
        ((C.deg (k + 1 + 1)).smul f ((C.deg (k + 1 + 1)).neg w)),
      (C.deg (k + 1)).neg ((C.d (k + 1)).toFun ((C.deg (k + 1 + 1)).neg w))) :
        (C.deg (k + 1 + 1)).carrier × (C.deg (k + 1)).carrier) = x
    refine Prod.ext ?_ ?_
    · show (C.deg (k + 1 + 1)).add ((C.d (k + 1 + 1)).toFun y1)
        ((C.deg (k + 1 + 1)).smul f ((C.deg (k + 1 + 1)).neg w)) = x.1
      rw [hy1, (C.deg (k + 1 + 1)).add_assoc, ← (C.deg (k + 1 + 1)).smul_add, add_neg', smul_zero',
        add_zero']
    · show (C.deg (k + 1)).neg ((C.d (k + 1)).toFun ((C.deg (k + 1 + 1)).neg w)) = x.2
      rw [rhom_neg, neg_neg', hw]

theorem koszul_acyclic : ∀ {r : Nat} (f : Fin r → R.carrier), IsRegularSeq f →
    IsAcyclicPositive (koszulComplex f)
  | 0, _, _ => fun _ _ _ => ⟨(), rfl⟩
  | r + 1, f, hf => by
    have hf' : IsRegularSeq (kRest f) := fun k x h => hf ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ x h
    have ih := koszul_acyclic (kRest f) hf'
    refine cone_acyclic (koszulComplex (kRest f)) (kTop f) ih ?_
    intro x ⟨w, hw⟩
    have h1 : IdealGen (kRest f) (R.mul (kTop f) (koszulToRing (kRest f) x)) := by
      rw [← ktr_smul, ← hw]
      exact img_sub (kRest f) w
    have h2 := hf ⟨r, Nat.lt_succ_self r⟩ (koszulToRing (kRest f) x) h1
    obtain ⟨w', hw'⟩ := (img_iff (kRest f) _).mpr h2
    exact ⟨w', ktr_inj (kRest f) _ _ hw'⟩

theorem cone_min (I : Ideal R) (C : ChainComplex R) (f : R.carrier) (hC : IsMinimalComplex I C)
    (hf : I.mem f) : IsMinimalComplex I (koszulStep C f) := by
  intro n x
  cases n with
  | zero =>
    show InIdealMul I (C.deg 0) ((C.deg 0).add ((C.d 0).toFun x.1) ((C.deg 0).smul f x.2))
    exact iim_add (hC 0 x.1) (iim_single hf _)
  | succ k =>
    show InIdealMul I (prodRMod (C.deg (k + 1)) (C.deg k))
      (((C.deg (k + 1)).add ((C.d (k + 1)).toFun x.1) ((C.deg (k + 1)).smul f x.2),
        (C.deg k).neg ((C.d k).toFun x.2)) : (C.deg (k + 1)).carrier × (C.deg k).carrier)
    exact iim_pair (iim_add (hC (k + 1) x.1) (iim_single hf _)) (iim_neg (hC k x.2))

theorem cone_min_rest (I : Ideal R) (C : ChainComplex R) (f : R.carrier)
    (hK : IsMinimalComplex I (koszulStep C f)) : IsMinimalComplex I C := by
  intro n x
  cases n with
  | zero =>
    have h : InIdealMul I (C.deg 0) ((C.deg 0).add ((C.d 0).toFun x) ((C.deg 0).smul f (C.deg 0).zero)) :=
      hK 0 ((x, (C.deg 0).zero) : (C.deg (0 + 1)).carrier × (C.deg 0).carrier)
    rw [smul_zero', add_zero'] at h
    exact h
  | succ k =>
    have h := iim_fst (hK (k + 1) ((x, (C.deg (k + 1)).zero) : (C.deg (k + 1 + 1)).carrier × (C.deg (k + 1)).carrier))
    have h' : InIdealMul I (C.deg (k + 1)) ((C.deg (k + 1)).add ((C.d (k + 1)).toFun x)
        ((C.deg (k + 1)).smul f (C.deg (k + 1)).zero)) := h
    rw [smul_zero', add_zero'] at h'
    exact h'

theorem iim_ktr {r : Nat} (f : Fin r → R.carrier) (I : Ideal R) {v : ((koszulComplex f).deg 0).carrier}
    (h : InIdealMul I ((koszulComplex f).deg 0) v) : I.mem (koszulToRing f v) := by
  induction h with
  | zero => rw [ktr_zero]; exact I.zero_mem
  | smul_add c hc u y _ ih =>
    rw [ktr_add, ktr_smul]
    have h1 := I.mul_mem (koszulToRing f u) hc
    rw [R.mul_comm] at h1
    exact I.add_mem h1 ih

theorem koszul_min_iff (I : Ideal R) : ∀ {r : Nat} (f : Fin r → R.carrier),
    IsMinimalComplex I (koszulComplex f) ↔ ∀ i : Fin r, I.mem (f i)
  | 0, _ => ⟨fun _ i => i.elim0, fun _ n x => by cases n <;> exact InIdealMul.zero⟩
  | r + 1, f => by
    have ih := koszul_min_iff I (kRest f)
    constructor
    · intro hK
      have hC : IsMinimalComplex I (koszulComplex (kRest f)) := cone_min_rest I _ (kTop f) hK
      have hr := ih.mp hC
      obtain ⟨u, hu⟩ := ktr_surj (kRest f) R.one
      have h0 : I.mem (koszulToRing (kRest f) (((koszulComplex (kRest f)).deg 0).add
          (((koszulComplex (kRest f)).d 0).toFun ((koszulComplex (kRest f)).deg (0 + 1)).zero)
          (((koszulComplex (kRest f)).deg 0).smul (kTop f) u))) :=
        iim_ktr (kRest f) I (hK 0 ((((koszulComplex (kRest f)).deg (0 + 1)).zero, u) :
          ((koszulComplex (kRest f)).deg (0 + 1)).carrier × ((koszulComplex (kRest f)).deg 0).carrier))
      rw [ktr_add, ktr_smul, hu, rhom_zero, ktr_zero, rmul_one, R.zero_add] at h0
      intro ⟨j, hj⟩
      by_cases hlt : j < r
      · exact hr ⟨j, hlt⟩
      · have heq : j = r := by omega
        subst heq
        exact h0
    · intro h
      exact cone_min I _ (kTop f) (ih.mpr (fun i => h _)) (h _)

theorem dga_d_zero (A : DGAlgebra R) : A.d A.mod.zero = A.mod.zero :=
  hom_zero' A.mod A.mod A.d A.d_add

theorem dga_p_zero (A : DGAlgebra R) : A.parity A.mod.zero = A.mod.zero :=
  hom_zero' A.mod A.mod A.parity A.parity_add

theorem mul_zero_r (A : DGAlgebra R) (a : A.mod.carrier) : A.mul a A.mod.zero = A.mod.zero :=
  hom_zero' A.mod A.mod (A.mul a) (A.left_distrib a)

theorem mul_zero_l (A : DGAlgebra R) (b : A.mod.carrier) : A.mul A.mod.zero b = A.mod.zero :=
  hom_zero' A.mod A.mod (fun x => A.mul x b) (fun x y => A.right_distrib x y b)

theorem mul_neg_l (A : DGAlgebra R) (a b : A.mod.carrier) :
    A.mul (A.mod.neg a) b = A.mod.neg (A.mul a b) :=
  hom_neg' A.mod A.mod (fun x => A.mul x b) (fun x y => A.right_distrib x y b) a

theorem dga_d_one (A : DGAlgebra R) : A.d A.one = A.mod.zero := by
  have h := A.d_mul A.one A.one
  rw [A.one_mul, A.mul_one, A.parity_one, A.one_mul] at h
  exact self_add_eq A.mod _ h.symm

theorem tate_odd_exists (A : DGAlgebra R) (z : A.mod.carrier) (hz_d : A.d z = A.mod.zero)
    (hz_even : A.parity z = z) (hz_comm : ∀ a, A.mul z a = A.mul a z) :
    ∃ t : (tateAdjoinOdd A z hz_d hz_even hz_comm).mod.carrier,
      (tateAdjoinOdd A z hz_d hz_even hz_comm).d t = (z, A.mod.zero) := by
  refine ⟨((A.mod.zero, A.one) : A.mod.carrier × A.mod.carrier), ?_⟩
  show ((A.mod.add (A.d A.mod.zero) (A.mul (A.parity A.one) z), A.d A.one) :
    A.mod.carrier × A.mod.carrier) = (z, A.mod.zero)
  rw [dga_d_zero, A.parity_one, A.one_mul, A.mod.zero_add, dga_d_one]

theorem iim_mul_left {I : Ideal R} (A : DGAlgebra R) (b : A.mod.carrier) {z : A.mod.carrier}
    (hz : InIdealMul I A.mod z) : InIdealMul I A.mod (A.mul b z) :=
  iim_hom (A.mul b) (A.left_distrib b) (fun r x => A.mul_smul r b x) hz

theorem tate_odd_min {I : Ideal R} (A : DGAlgebra R) (z : A.mod.carrier) (hz_d : A.d z = A.mod.zero)
    (hz_even : A.parity z = z) (hz_comm : ∀ a, A.mul z a = A.mul a z) (hA : IsMinimalDGA I A)
    (hz : InIdealMul I A.mod z) : IsMinimalDGA I (tateAdjoinOdd A z hz_d hz_even hz_comm) := by
  intro a
  show InIdealMul I (prodRMod A.mod A.mod)
    ((A.mod.add (A.d a.1) (A.mul (A.parity a.2) z), A.d a.2) : A.mod.carrier × A.mod.carrier)
  exact iim_pair (iim_add (hA a.1) (iim_mul_left A _ hz)) (hA a.2)

theorem dp_dd (A : DGAlgebra R) (z : A.mod.carrier) (hz : A.d z = A.mod.zero)
    (hp : A.parity z = A.mod.neg z) (hzz : A.mul z z = A.mod.zero) (f : DivPowerCarrier A) :
    tateDivPowerDiff A z (tateDivPowerDiff A z f) = (divPowerMod A).zero := by
  apply Subtype.ext
  funext k
  show A.mod.add (A.d (A.mod.add (A.d (f.1 k)) (A.mul (A.parity (f.1 (k + 1))) z)))
    (A.mul (A.parity (A.mod.add (A.d (f.1 (k + 1))) (A.mul (A.parity (f.1 (k + 1 + 1))) z))) z) = A.mod.zero
  rw [A.d_add, A.d_d, A.d_mul, A.d_parity, hz, A.parity_add, A.parity_mul, A.parity_inv,
    A.parity_inv, hp, A.right_distrib, A.mul_assoc, mul_neg_l, mul_neg_l, hzz, neg_zero',
    mul_zero_r, mul_zero_r, add_zero', add_zero', A.mod.zero_add, A.mod.add_left_neg]

theorem dp_exists (A : DGAlgebra R) (z : A.mod.carrier) :
    ∃ t : DivPowerCarrier A, tateDivPowerDiff A z t = divPowerEmbed A z := by
  refine ⟨⟨fun k => if k = 1 then A.one else A.mod.zero, ⟨1, fun k hk => if_neg (by omega)⟩⟩, ?_⟩
  apply Subtype.ext
  funext k
  cases k with
  | zero =>
    show A.mod.add (A.d (if 0 = 1 then A.one else A.mod.zero))
      (A.mul (A.parity (if 0 + 1 = 1 then A.one else A.mod.zero)) z) = z
    rw [if_neg (show ¬ (0 = 1) by omega), if_pos (show 0 + 1 = 1 by omega), dga_d_zero, A.parity_one,
      A.one_mul, A.mod.zero_add]
  | succ j =>
    show A.mod.add (A.d (if j + 1 = 1 then A.one else A.mod.zero))
      (A.mul (A.parity (if j + 1 + 1 = 1 then A.one else A.mod.zero)) z) = A.mod.zero
    rw [if_neg (show ¬ (j + 1 + 1 = 1) by omega), dga_p_zero, mul_zero_l, add_zero']
    by_cases h : j + 1 = 1
    · rw [if_pos h, dga_d_one]
    · rw [if_neg h, dga_d_zero]

def dpSingle (A : DGAlgebra R) (n : Nat) (a : A.mod.carrier) : DivPowerCarrier A :=
  ⟨fun k => if k = n then a else A.mod.zero, ⟨n, fun k hk => if_neg (by omega)⟩⟩

def dpTrunc (A : DGAlgebra R) (g : DivPowerCarrier A) (N : Nat) : DivPowerCarrier A :=
  ⟨fun k => if k ≤ N then g.1 k else A.mod.zero, ⟨N, fun k hk => if_neg (by omega)⟩⟩

theorem iim_dpSingle {I : Ideal R} (A : DGAlgebra R) (n : Nat) {a : A.mod.carrier}
    (h : InIdealMul I A.mod a) : InIdealMul I (divPowerMod A) (dpSingle A n a) := by
  induction h with
  | zero =>
    have e : dpSingle A n A.mod.zero = (divPowerMod A).zero := by
      apply Subtype.ext
      funext k
      show (if k = n then A.mod.zero else A.mod.zero) = A.mod.zero
      exact ite_self _
    rw [e]
    exact InIdealMul.zero
  | smul_add r hr b y _ ih =>
    have e : dpSingle A n (A.mod.add (A.mod.smul r b) y) =
        (divPowerMod A).add ((divPowerMod A).smul r (dpSingle A n b)) (dpSingle A n y) := by
      apply Subtype.ext
      funext k
      show (if k = n then A.mod.add (A.mod.smul r b) y else A.mod.zero) =
        A.mod.add (A.mod.smul r (if k = n then b else A.mod.zero)) (if k = n then y else A.mod.zero)
      by_cases hk : k = n
      · rw [if_pos hk, if_pos hk, if_pos hk]
      · rw [if_neg hk, if_neg hk, if_neg hk, smul_zero', add_zero']
    rw [e]
    exact InIdealMul.smul_add r hr _ _ ih

theorem iim_dpTrunc {I : Ideal R} (A : DGAlgebra R) (g : DivPowerCarrier A)
    (hg : ∀ k, InIdealMul I A.mod (g.1 k)) : ∀ N, InIdealMul I (divPowerMod A) (dpTrunc A g N)
  | 0 => by
    have e : dpTrunc A g 0 = dpSingle A 0 (g.1 0) := by
      apply Subtype.ext
      funext k
      show (if k ≤ 0 then g.1 k else A.mod.zero) = (if k = 0 then g.1 0 else A.mod.zero)
      by_cases hk : k = 0
      · subst hk
        rw [if_pos (Nat.le_refl 0), if_pos rfl]
      · rw [if_neg (show ¬ (k ≤ 0) by omega), if_neg hk]
    rw [e]
    exact iim_dpSingle A 0 (hg 0)
  | N + 1 => by
    have e : dpTrunc A g (N + 1) =
        (divPowerMod A).add (dpSingle A (N + 1) (g.1 (N + 1))) (dpTrunc A g N) := by
      apply Subtype.ext
      funext k
      show (if k ≤ N + 1 then g.1 k else A.mod.zero) =
        A.mod.add (if k = N + 1 then g.1 (N + 1) else A.mod.zero) (if k ≤ N then g.1 k else A.mod.zero)
      by_cases h1 : k = N + 1
      · subst h1
        rw [if_pos (Nat.le_refl _), if_pos rfl, if_neg (show ¬ (N + 1 ≤ N) by omega), add_zero']
      · by_cases h2 : k ≤ N
        · rw [if_pos (show k ≤ N + 1 by omega), if_neg h1, if_pos h2, A.mod.zero_add]
        · rw [if_neg (show ¬ (k ≤ N + 1) by omega), if_neg h1, if_neg h2, A.mod.zero_add]
    rw [e]
    exact iim_add (iim_dpSingle A (N + 1) (hg (N + 1))) (iim_dpTrunc A g hg N)

theorem dp_decomp {I : Ideal R} (A : DGAlgebra R) (g : DivPowerCarrier A)
    (hg : ∀ k, InIdealMul I A.mod (g.1 k)) : InIdealMul I (divPowerMod A) g := by
  obtain ⟨N, hN⟩ := g.2
  have e : dpTrunc A g N = g := by
    apply Subtype.ext
    funext k
    show (if k ≤ N then g.1 k else A.mod.zero) = g.1 k
    by_cases hk : k ≤ N
    · rw [if_pos hk]
    · rw [if_neg hk, hN k (by omega)]
  have h := iim_dpTrunc A g hg N
  rw [e] at h
  exact h

theorem dp_min {I : Ideal R} (A : DGAlgebra R) (z : A.mod.carrier) (hA : IsMinimalDGA I A)
    (hz : InIdealMul I A.mod z) (f : DivPowerCarrier A) :
    InIdealMul I (divPowerMod A) (tateDivPowerDiff A z f) :=
  dp_decomp A _ (fun k => iim_add (hA (f.1 k)) (iim_mul_left A (A.parity (f.1 (k + 1))) hz))

theorem transport_mem {I : Ideal R} (M : RMod R) (h0 : M = ringRMod R) (v : M.carrier)
    (hv : InIdealMul I M v) : I.mem (Eq.mp (congrArg RMod.carrier h0) v) := by
  subst h0
  exact iim_ring hv

theorem part5 (m I : Ideal R) (C : ChainComplex R) (h0 : C.deg 0 = ringRMod R)
    (himg : ∀ x : R.carrier,
      (∃ y : (C.deg 1).carrier, Eq.mp (congrArg RMod.carrier h0) ((C.d 0).toFun y) = x) ↔ I.mem x)
    (hmin : IsMinimalComplex m C) (x : R.carrier) (hx : I.mem x) : m.mem x := by
  obtain ⟨y, hy⟩ := (himg x).mpr hx
  rw [← hy]
  exact transport_mem (C.deg 0) h0 _ (hmin 0 y)

theorem ig_fin0 {r : Nat} (f : Fin r → R.carrier) (hr : r = 0) {y : R.carrier} (h : IdealGen f y) :
    y = R.zero := by
  induction h with
  | zero => rfl
  | smul_add i _ _ _ _ => exact absurd i.isLt (by omega)

theorem part6a : IsAcyclicPositive (koszulComplex (R := intCommRing) (fun _ : Fin 1 => (2 : Int))) := by
  apply koszul_acyclic
  intro k x h
  have h1 := ig_fin0 _ (by have := k.isLt; omega) h
  have h2 : Int.mul 2 x = 0 := h1
  have h3 : ∀ y : Int, Int.mul 2 y = 0 → y = 0 := fun y hy => by
    have hy' : 2 * y = 0 := hy
    omega
  have h4 : x = intCommRing.zero := h3 x h2
  rw [h4]
  exact IdealGen.zero

theorem part6b : ∀ (C : ChainComplex intCommRing) (h0 : C.deg 0 = ringRMod intCommRing),
    (∀ x : Int,
      (∃ y : (C.deg 1).carrier, Eq.mp (congrArg RMod.carrier h0) ((C.d 0).toFun y) = x) ↔
      (intPrincipalIdeal 2).mem x) →
    ¬ IsMinimalComplex (intPrincipalIdeal 3) C := by
  intro C h0 himg hmin
  obtain ⟨k, hk⟩ := part5 (intPrincipalIdeal 3) (intPrincipalIdeal 2) C h0 himg hmin (2 : Int)
    ⟨1, (Int.mul_one 2).symm⟩
  have hk' : (2 : Int) = 3 * k := hk
  omega

end OMA.S_mo_104447.Aux

theorem OMA.solution : type_of% @OMA.S_mo_104447.main := by
  refine ⟨fun R r f => ⟨OMA.S_mo_104447.Aux.img_iff f, OMA.S_mo_104447.Aux.koszul_acyclic f⟩,
    fun L r f => OMA.S_mo_104447.Aux.koszul_min_iff L.maxIdeal f,
    fun L A z hz_d hz_even hz_comm =>
      ⟨OMA.S_mo_104447.Aux.tate_odd_exists A z hz_d hz_even hz_comm,
        fun hA hz => OMA.S_mo_104447.Aux.tate_odd_min A z hz_d hz_even hz_comm hA hz⟩,
    fun L A z hz hp hzz =>
      ⟨OMA.S_mo_104447.Aux.dp_dd A z hz hp hzz, OMA.S_mo_104447.Aux.dp_exists A z,
        fun hA hz' f => OMA.S_mo_104447.Aux.dp_min A z hA hz' f⟩,
    fun R m I C h0 himg hmin => OMA.S_mo_104447.Aux.part5 m I C h0 himg hmin,
    OMA.S_mo_104447.Aux.part6a, OMA.S_mo_104447.Aux.part6b⟩
