import OMAStatements.S_mo_480954
import Mathlib

-- Problem: mo-480954
-- Upstream: https://mathoverflow.net/questions/480954
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_480954
namespace OMA.Aux_mo_480954

instance (G : AbGrp) : Zero G.Carrier := ⟨G.zero⟩
instance (G : AbGrp) : Add G.Carrier := ⟨G.add⟩
instance (G : AbGrp) : Neg G.Carrier := ⟨G.neg⟩

instance grp (G : AbGrp) : AddCommGroup G.Carrier where
  zero := G.zero
  add := G.add
  neg := G.neg
  sub := abSub G
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := abNsmul G
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
  neg_add_cancel := G.add_left_neg

variable {A B C D E A' B' C' D' E' : AbGrp}

lemma mz (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply add_left_cancel (a := f.toFun A.zero)
  change B.add _ _ = B.add _ B.zero
  rw [← f.map_add, A.zero_add, B.add_comm, B.zero_add]

def hom (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  ⟨⟨f.toFun, mz f⟩, f.map_add⟩

lemma ms (f : AbHom A B) (x y) :
    f.toFun (abSub A x y) = abSub B (f.toFun x) (f.toFun y) :=
  map_sub (hom f) x y

lemma mn (f : AbHom A B) (n : ℕ) (x) :
    f.toFun (abNsmul A n x) = abNsmul B n (f.toFun x) :=
  map_nsmul (hom f) n x

lemma cancel (G : AbGrp) (x y : G.Carrier) : G.add (abSub G x y) y = x :=
  sub_add_cancel x y

lemma same (G : AbGrp) (x : G.Carrier) : abSub G x x = G.zero := sub_self x

lemma five {a : AbHom A B} {b : AbHom B C} {c : AbHom C D} {d : AbHom D E}
    {i : AbHom A' B'} {j : AbHom B' C'} {k : AbHom C' D'} {l : AbHom D' E'}
    {u : AbHom A A'} {v : AbHom B B'} {w : AbHom C C'} {s : AbHom D D'} {t : AbHom E E'}
    (ab : IsExactAt a b) (bc : IsExactAt b c) (cd : IsExactAt c d)
    (ij : IsExactAt i j) (jk : IsExactAt j k) (kl : IsExactAt k l)
    (h₁ : ∀ x, v.toFun (a.toFun x) = i.toFun (u.toFun x))
    (h₂ : ∀ x, w.toFun (b.toFun x) = j.toFun (v.toFun x))
    (h₃ : ∀ x, s.toFun (c.toFun x) = k.toFun (w.toFun x))
    (h₄ : ∀ x, t.toFun (d.toFun x) = l.toFun (s.toFun x))
    (hu : IsSurj u) (hv : IsBij v) (hs : IsBij s) (ht : IsInj t) : IsBij w := by
  constructor
  · have ker (x) (hx : w.toFun x = C'.zero) : x = C.zero := by
      obtain ⟨y, rfl⟩ := bc.2 x (hs.1 _ _ (by rw [h₃, hx, mz, mz]))
      obtain ⟨z, hz⟩ := ij.2 _ ((h₂ y).symm.trans hx)
      obtain ⟨r, rfl⟩ := hu z
      rw [← hv.1 _ _ ((h₁ r).trans hz), ab.1]
    intro x y h
    exact sub_eq_zero.mp (ker (abSub C x y) (by rw [ms, h, same]))
  · intro x
    obtain ⟨y, hy⟩ := hs.2 (k.toFun x)
    obtain ⟨z, rfl⟩ := cd.2 y (ht _ _ (by rw [h₄, hy, kl.1, mz]))
    obtain ⟨r, hr⟩ := jk.2 (abSub C' x (w.toFun z)) (by rw [ms, ← h₃, hy, same])
    obtain ⟨q, rfl⟩ := hv.2 r
    exact ⟨C.add (b.toFun q) z, by rw [w.map_add, h₂, hr, cancel]⟩

lemma divKer (f : AbHom A B) (n) (h : IsModNBij f n) : HasUniqNDivKerCoker f n := by
  obtain ⟨hi, ht, hm, hs⟩ := h
  refine ⟨fun x hx hn => hi x hn hx, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := hm x ⟨B.zero, by rw [hx]; exact nsmul_zero n⟩
    obtain ⟨z, hz, he⟩ := ht (f.toFun y) (by rw [← mn, hx])
    refine ⟨abSub A y z, by rw [ms, he, same], ?_⟩
    change n • (y - z) = n • y
    rw [smul_sub]
    change n • y - abNsmul A n z = _
    rw [hz]
    exact sub_zero _
  · rintro y ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := hm x ⟨y, hx.symm⟩
    obtain ⟨r, _, hr⟩ := ht (abSub B y (f.toFun z)) (by
      change n • (y - f.toFun z) = 0
      rw [smul_sub]
      exact sub_eq_zero.mpr ((mn f n z).symm.trans hx).symm)
    exact ⟨A.add r z, by rw [f.map_add, hr, cancel]⟩
  · intro y
    obtain ⟨x, z, hz⟩ := hs y
    exact ⟨z, x, by rw [hz, cancel]⟩

lemma kum (n) (K : KummerMor n) (u : IsBij K.fUmod) (v : IsBij K.fH1mu)
    (w : IsBij K.fH2mu) (t : IsInj K.fBrTors) : IsModNBij K.fPic n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx he
    obtain ⟨y, rfl⟩ := K.k1Y_surj_tors x hx
    obtain ⟨z, hz⟩ := K.k1X_exact.2 _ ((K.sq1b y).symm.trans he)
    obtain ⟨r, rfl⟩ := u.2 z
    rw [← v.1 _ _ ((K.sq1a r).trans hz), K.k1Y_exact.1]
  · intro x hx
    obtain ⟨y, rfl⟩ := K.k1X_surj_tors x hx
    obtain ⟨z, rfl⟩ := v.2 y
    exact ⟨_, K.k1Y_im_tors z, K.sq1b z⟩
  · intro x hx
    exact (K.k2Y_ker x).mp (w.1 _ _ (by rw [K.sq2a, (K.k2X_ker _).mpr hx, mz]))
  · intro x
    obtain ⟨y, hy⟩ := w.2 (K.iX2.toFun x)
    obtain ⟨z, rfl⟩ := K.k2Y_exact.2 y (t _ _ (by rw [K.sq2b, hy, K.k2X_exact.1, mz]))
    exact ⟨z, (K.k2X_ker _).mp (by rw [ms, ← K.sq2a, hy, same])⟩


def I : AbHom intAbGrp intAbGrp := ⟨id, fun _ _ => rfl⟩
def Z : AbHom intAbGrp intAbGrp := ⟨fun _ => intAbGrp.zero, fun _ _ => rfl⟩
lemma iz : IsExactAt I Z := ⟨fun _ => rfl, fun x _ => ⟨x, rfl⟩⟩
lemma zi : IsExactAt Z I := ⟨fun _ => rfl, fun _ h => ⟨intAbGrp.zero, h.symm⟩⟩
lemma ib : IsBij I := ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
lemma zn : ¬ IsInj Z := fun h => (by decide : (0 : ℤ) ≠ 1) (h (0 : ℤ) (1 : ℤ) rfl)

def failure : ExpSeqMor :=
  ⟨intAbGrp, intAbGrp, intAbGrp, intAbGrp, intAbGrp, intAbGrp, intAbGrp, intAbGrp,
   intAbGrp, intAbGrp, intAbGrp, intAbGrp, intAbGrp, intAbGrp, intAbGrp, intAbGrp,
   Z, I, Z, I, Z, I, Z, Z, I, Z, I, Z, I, Z,
   zi, iz, zi, iz, zi, iz, zi, iz, zi, iz, zi, iz,
   I, Z, Z, I, I, I, I, I,
   fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
   fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma im (n : ℕ) (x : ℤ) : abNsmul intAbGrp n x = (n : ℤ) * x := by
  induction n with
  | zero => exact (zero_mul x).symm
  | succ n ih =>
    change Int.add (abNsmul intAbGrp n x) x = _
    erw [ih, Nat.cast_succ, add_mul, one_mul]; rfl

lemma frob (p n : ℕ) (hn : n > 0) (h : Nat.gcd n p = 1) :
    IsModNBij (frobPicHom p) n := by
  have cop : IsCoprime (n : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by
    simp only [Int.natAbs_natCast]; exact h)
  have ker (x : ℤ) (hx : abNsmul intAbGrp n x = intAbGrp.zero) : x = 0 := by
    rw [im] at hx
    exact (mul_eq_zero.mp hx).resolve_left (by omega)
  refine ⟨fun x hx _ => ker x hx, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨intAbGrp.zero, nsmul_zero n, (mul_zero (p : ℤ)).trans (ker y hy).symm⟩
  · rintro x ⟨y, hy⟩
    change ℤ at x y
    erw [im] at hy
    obtain ⟨z, hz⟩ := cop.dvd_of_dvd_mul_left (show (n : ℤ) ∣ (p : ℤ) * (x : ℤ) from ⟨y, hy.symm⟩)
    exact ⟨z, (im n z).trans hz.symm⟩
  · intro y
    change ℤ at y
    obtain ⟨a, b, hab⟩ := cop
    refine ⟨b * (y : ℤ), a * (y : ℤ), ?_⟩
    erw [im]
    change (n : ℤ) * (a * (y : ℤ)) = (y : ℤ) - p * (b * (y : ℤ))
    linear_combination (y : ℤ) * hab

lemma fm (p : ℕ) (hp : p ≥ 2) (n : ℕ) (x : Fin p) :
    (abNsmul (zmodAbGrp p hp) n x : Fin p).val = (n * x.val) % p := by
  induction n with
  | zero => simp [abNsmul, zmodAbGrp]
  | succ n ih =>
    change ((abNsmul (zmodAbGrp p hp) n x : Fin p).val + x.val) % p = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

lemma pm (n : ℕ) (x : A.Carrier) (y : B.Carrier) :
    abNsmul (prodAbGrp A B) n (x,y) = (abNsmul A n x, abNsmul B n y) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => (prodAbGrp A B).add z (x,y)) ih


lemma cusp (p : ℕ) (hp : p ≥ 2) (n) (h : Nat.gcd n p = 1) :
    IsModNBij (cuspPicHom p hp) n := by
  let G := zmodAbGrp p hp
  have ker (x : G.Carrier) (hx : abNsmul G n x = G.zero) : x = G.zero := by
    change Fin p at x
    have e := fm p hp n x
    have z : (n * x.val) % p = 0 := e.symm.trans (congrArg Fin.val hx)
    have d := (Nat.Coprime.symm (show n.Coprime p from h)).dvd_of_dvd_mul_left
      (Nat.dvd_of_mod_eq_zero z)
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt d x.isLt)
  have inj : Function.Injective (abNsmul G n) := by
    intro x y he
    apply sub_eq_zero.mp
    apply ker
    change n • (x - y) = 0
    rw [smul_sub]
    exact sub_eq_zero.mpr he
  let _ : Finite G.Carrier := inferInstanceAs (Finite (Fin p))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ hx he
    exact Prod.ext he (ker y (congrArg Prod.snd ((pm (A := intAbGrp) (B := G) n x y).symm.trans hx)))
  · intro y hy
    refine ⟨(y, G.zero), (pm (A := intAbGrp) (B := G) n y G.zero).trans ?_, rfl⟩
    exact Prod.ext hy (nsmul_zero n)
  · rintro ⟨x,y⟩ ⟨z,hz⟩
    obtain ⟨r, hr⟩ := Finite.surjective_of_injective inj y
    exact ⟨(z,r), (pm (A := intAbGrp) (B := G) n z r).trans (Prod.ext hz hr)⟩
  · intro y
    exact ⟨(y,G.zero), intAbGrp.zero, (nsmul_zero n).trans (same intAbGrp y).symm⟩


lemma tors (f : AbHom A B) (h : IsBij f) : IsTorsBij f := by
  refine ⟨fun x y _ _ => h.1 x y, ?_⟩
  rintro y ⟨n, hn, hy⟩
  obtain ⟨x, rfl⟩ := h.2 y
  exact ⟨x, ⟨n, hn, h.1 _ _ (by rw [mn, hy, mz])⟩, rfl⟩

end OMA.Aux_mo_480954
open OMA.Aux_mo_480954

theorem OMA.solution : type_of% @OMA.S_mo_480954.main := by
  refine ⟨?_, ⟨?_, ⟨failure, ib, ib, ib, zn, zn⟩⟩, ⟨divKer, ?_⟩, ?_⟩
  · intro E
    constructor
    · exact five E.exY1 E.exY2 E.exY3 E.exX1 E.exX2 E.exX3 E.sq1 E.sq2 E.sq3 E.sq4
    · intro a b c d
      have h := five E.exY4 E.exY5 E.exY6 E.exX4 E.exX5 E.exX6 E.sq4 E.sq5 E.sq6 E.sq7 a b c d
      exact ⟨h, tors _ h⟩
  · intro W V T h
    have bij : Function.Bijective T.map.toFun := ⟨fun _ _ => h.1 _ _, h.2⟩
    let g := Function.surjInv bij.2
    have gl : Function.LeftInverse g T.map.toFun := Function.leftInverse_surjInv bij
    have gr : Function.RightInverse g T.map.toFun := Function.rightInverse_surjInv bij.2
    let F : Gr0 W → Gr0 V := Quot.map T.map.toFun (by
      intro x y he
      unfold Gr0Rel
      rw [← ms]
      exact T.pres_F1 _ he)
    let G : Gr0 V → Gr0 W := Quot.map g (by
      intro x y he
      have hz : V.F1 (T.map.toFun (abSub W.ambient (g x) (g y))) := by
        rw [ms, gr x, gr y]
        exact he
      obtain ⟨z, hz', eq⟩ := T.strict_F1 _ hz
      unfold Gr0Rel
      exact (h.1 _ _ eq) ▸ hz')
    have left : Function.LeftInverse G F := by
      intro x
      induction x using Quot.ind with
      | _ x => exact congrArg (Quot.mk (Gr0Rel W)) (gl x)
    refine ⟨F, fun _ => rfl, fun _ _ e => left.injective e, ?_⟩
    intro x
    induction x using Quot.ind with
    | _ y => exact ⟨Quot.mk _ (g y), congrArg (Quot.mk (Gr0Rel V)) (gr y)⟩
  · intro n K u v w t
    have h := kum n K u v w t
    exact ⟨h, divKer _ _ h⟩
  · intro p hp
    refine ⟨frob p, ?_, fun n _ => cusp p hp n, ?_⟩
    · intro hs
      obtain ⟨x, hx⟩ := hs (1 : ℤ)
      have := Int.eq_one_of_dvd_one (a := (p : ℤ)) (by omega) ⟨x, hx.symm⟩
      omega
    · intro hi
      let x : Fin p := ⟨0, by omega⟩
      let y : Fin p := ⟨1, by omega⟩
      have he := hi ((0 : ℤ), x) ((0 : ℤ), y) rfl
      exact (by decide : (0 : ℕ) ≠ 1) (congrArg (fun z : ℤ × Fin p => z.2.val) he)

