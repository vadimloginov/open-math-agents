import OMAStatements.S_mo_279637
import Mathlib

-- Problem: mo-279637
-- Upstream: https://mathoverflow.net/questions/279637
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_279637
open OMA.S_mo_279637

theorem pair (x y : SignedGen) : isInversePair x y = true ↔ y = x.neg := by
  rcases x with ⟨g,s⟩
  rcases y with ⟨k,t⟩
  cases g <;> cases k <;> cases s <;> cases t <;> decide

theorem nn (x : SignedGen) : x.neg.neg = x := by simp [SignedGen.neg]

theorem tail (x : SignedGen) (w) (h : IsReduced (x :: w)) : IsReduced w := by
  cases w with
  | nil => trivial
  | cons => exact h.2

theorem red (x : SignedGen) (w) (h : IsReduced w) : IsReduced (consRed x w) := by
  cases w with
  | nil => trivial
  | cons y w =>
    rw [consRed]
    split
    · exact tail y w h
    · exact ⟨by simp_all, h⟩

theorem undo (x : SignedGen) (w) (h : IsReduced w) :
    consRed x (consRed x.neg w) = w := by
  cases w with
  | nil => simp [consRed, pair]
  | cons y w =>
    rw [consRed]
    split
    next e =>
      rw [pair, nn] at e
      subst y
      cases w with
      | nil => rfl
      | cons z w => simp [consRed, show isInversePair x z = false from h.1]
    · simp [consRed, pair]

theorem mred (u v) (h : IsReduced v) : IsReduced (mulRed u v) := by
  induction u with
  | nil => exact h
  | cons x u ih => exact red x _ ih

theorem act (x u v) (hu : IsReduced u) (hv : IsReduced v) :
    mulRed (consRed x u) v = consRed x (mulRed u v) := by
  cases u with
  | nil => rfl
  | cons y u =>
    rw [consRed]
    split
    next e =>
      rw [(pair x y).mp e, mulRed, undo x _ (mred u v hv)]
    · rfl

theorem massoc (u v w) (hv : IsReduced v) (hw : IsReduced w) :
    mulRed (mulRed u v) w = mulRed u (mulRed v w) := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [mulRed, act _ _ _ (mred u v hv) hw, ih, mulRed]

instance : Mul FreeWord := ⟨fun u v => ⟨mulRed u.val v.val, mred _ _ v.property⟩⟩
instance : One FreeWord := ⟨⟨[], trivial⟩⟩

def letter (x : SignedGen) : FreeWord := ⟨[x], trivial⟩

def pack (u) (h : IsReduced u) : FreeWord := ⟨u,h⟩

theorem prependEq (x u) (h : IsReduced (x :: u)) :
    pack (x :: u) h = letter x * pack u (tail x u h) := by
  apply Subtype.ext
  change x :: u = consRed x u
  cases u with
  | nil => rfl
  | cons y u => simp [consRed, show isInversePair x y = false from h.1]

def backwards : List SignedGen → FreeWord
  | [] => 1
  | x :: u => backwards u * letter x.neg

instance : Inv FreeWord := ⟨fun w => backwards w.val⟩

theorem fa (u v w : FreeWord) : u * v * w = u * (v * w) :=
  Subtype.ext (massoc _ _ _ v.property w.property)

instance : Group FreeWord := Group.ofLeftAxioms fa (fun _ => rfl) (by
  rintro ⟨u,h⟩
  change backwards u * pack u h = 1
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [backwards, prependEq x u h, fa]
    have e : ∀ v : FreeWord, letter x.neg * (letter x * v) = v := by
      intro v
      apply Subtype.ext
      change consRed x.neg (consRed x v.val) = v.val
      simpa only [nn] using undo x.neg _ v.property
    rw [e, ih])

theorem linv (x : SignedGen) : letter x.neg = (letter x)⁻¹ := by
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change consRed x [x.neg] = []
  simp [consRed, pair]

variable {A H : Type} [Group H]

def ev (f : A → H) (u : List A) := (u.map f).prod

theorem app (f : A → H) (u v) : ev f (u ++ v) = ev f u * ev f v := by
  simp [ev]

def sg (x y : H) (s : SignedGen) : H :=
  let z := match s.gen with
    | .a => x
    | .b => y
  if s.sign then z else z⁻¹

theorem sgneg (x y : H) (s) : sg x y s.neg = (sg x y s)⁻¹ := by
  rcases s with ⟨g,t⟩
  cases t <;> simp [sg, SignedGen.neg]

theorem evcons (x y : H) (s u) :
    ev (sg x y) (consRed s u) = sg x y s * ev (sg x y) u := by
  cases u with
  | nil => rfl
  | cons t u =>
    rw [consRed]
    split
    next e =>
      rw [(pair s t).mp e]
      simp [ev, sgneg]
    · rfl

def liftF (x y : H) : FreeWord →* H where
  toFun w := ev (sg x y) w.val
  map_one' := rfl
  map_mul' := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩
    change ev (sg x y) (mulRed u v) = ev (sg x y) u * ev (sg x y) v
    clear hu
    induction u with
    | nil => exact (one_mul _).symm
    | cons s u ih => rw [mulRed, evcons, ih, ← mul_assoc]; rfl

theorem liftA (x y : H) : liftF x y freeGenA = x := mul_one x
theorem liftB (x y : H) : liftF x y freeGenB = y := mul_one y

theorem extF (f g : FreeWord →* H) (ha : f freeGenA = g freeGenA)
    (hb : f freeGenB = g freeGenB) (w : FreeWord) : f w = g w := by
  have e (s) : f (letter s) = g (letter s) := by
    rcases s with ⟨k,t⟩
    cases t
    · change f (letter (SignedGen.mk k true).neg) = g (letter (SignedGen.mk k true).neg)
      rw [linv, map_inv, map_inv]
      cases k
      · exact congrArg Inv.inv ha
      · exact congrArg Inv.inv hb
    · cases k
      · exact ha
      · exact hb
  rcases w with ⟨u,h⟩
  change f (pack u h) = g (pack u h)
  induction u with
  | nil => exact (map_one f).trans (map_one g).symm
  | cons s u ih => rw [prependEq s u h, map_mul, map_mul, e, ih]

class Rules (R : List A → List A → Prop) where
  ctx : ∀ l r u v, R u v → R (l ++ u ++ r) (l ++ v ++ r)
  flipG : A → A
  cancel : ∀ x, R [flipG x,x] []

variable {R : List A → List A → Prop} [Rules R]

instance : Mul (Quot R) := ⟨Quot.lift₂ (fun u v => Quot.mk R (u ++ v))
  (fun u _ _ h => Quot.sound (by simpa using Rules.ctx u [] _ _ h))
  (fun _ _ v h => Quot.sound (by simpa using Rules.ctx [] v _ _ h))⟩
instance : One (Quot R) := ⟨Quot.mk R []⟩

theorem qa (u v w : Quot R) : u * v * w = u * (v * w) := by
  induction u using Quot.inductionOn with | _ u =>
  induction v using Quot.inductionOn with | _ v =>
  induction w using Quot.inductionOn with | _ w =>
  exact congrArg (Quot.mk R) (List.append_assoc u v w)

theorem qi (u : Quot R) : ∃ v, v * u = 1 := by
  induction u using Quot.inductionOn with | _ u =>
  induction u with
  | nil => exact ⟨1,rfl⟩
  | cons x u ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v * Quot.mk R [Rules.flipG (R := R) x], ?_⟩
    rw [qa]
    change v * Quot.mk R ([Rules.flipG (R := R) x,x] ++ u) = 1
    have e : Quot.mk R ([Rules.flipG (R := R) x,x] ++ u) = Quot.mk R u :=
      Quot.sound (by simpa using Rules.ctx [] u _ _ (Rules.cancel (R := R) x))
    rw [e,h]

noncomputable instance : Inv (Quot R) := ⟨fun u => (qi u).choose⟩
noncomputable instance : Group (Quot R) := Group.ofLeftAxioms qa
  (fun u => Quot.inductionOn u (fun _ => rfl)) (fun u => (qi u).choose_spec)

instance : Rules WedgeRel where
  ctx l r _ _ h := by
    cases h with
    | cancel u v x => simpa [List.append_assoc] using WedgeRel.cancel (l ++ u) (v ++ r) x
  flipG := SignedGen.neg
  cancel x := by simpa [nn] using WedgeRel.cancel [] [] x.neg

theorem pn (x : SignedPuncGen) : x.neg.neg = x := by simp [SignedPuncGen.neg]

instance : Rules PuncTorusRel where
  ctx l r _ _ h := by
    cases h with
    | cancel u v x => simpa [List.append_assoc] using PuncTorusRel.cancel (l ++ u) (v ++ r) x
    | attach u v => simpa [List.append_assoc] using PuncTorusRel.attach (l ++ u) (v ++ r)
  flipG := SignedPuncGen.neg
  cancel x := by simpa [pn] using PuncTorusRel.cancel [] [] x.neg

instance : Rules TorusRel where
  ctx l r _ _ h := by
    cases h with
    | cancel u v x => simpa [List.append_assoc] using TorusRel.cancel (l ++ u) (v ++ r) x
    | attach u v => simpa [List.append_assoc] using TorusRel.attach (l ++ u) (v ++ r)
    | fillPuncture u v => simpa [List.append_assoc] using TorusRel.fillPuncture (l ++ u) (v ++ r)
  flipG := SignedPuncGen.neg
  cancel x := by simpa [pn] using TorusRel.cancel [] [] x.neg

def liftQ (f : A → H) (h : ∀ u v, R u v → ev f u = ev f v) : Quot R →* H where
  toFun := Quot.lift (ev f) h
  map_one' := rfl
  map_mul' u v := Quot.inductionOn u fun l => Quot.inductionOn v fun r => app f l r

theorem extQ (f g : Quot R →* H)
    (h : ∀ s, f (Quot.mk R [s]) = g (Quot.mk R [s])) (w) : f w = g w := by
  induction w using Quot.inductionOn with | _ u =>
  induction u with
  | nil => exact (map_one f).trans (map_one g).symm
  | cons s u ih =>
    change f (Quot.mk R [s] * Quot.mk R u) = g (Quot.mk R [s] * Quot.mk R u)
    rw [map_mul, map_mul, h, ih]

theorem qneg (s : A) :
    Quot.mk R [Rules.flipG (R := R) s] = (Quot.mk R [s])⁻¹ :=
  (inv_eq_of_mul_eq_one_left (Quot.sound (Rules.cancel (R := R) s))).symm

def comm (x y : H) := x * (y * (x⁻¹ * y⁻¹))

def ps (x y : H) (s : SignedPuncGen) : H :=
  let z := match s.gen with
    | .a => x
    | .b => y
    | .c => comm x y
  if s.sign then z else z⁻¹

theorem psneg (x y : H) (s) : ps x y s.neg = (ps x y s)⁻¹ := by
  rcases s with ⟨k,t⟩
  cases t <;> simp [ps, SignedPuncGen.neg]

theorem att (x y : H) (u v) :
    ev (ps x y) (u ++ [⟨.c,true⟩] ++ v) = ev (ps x y) (u ++ puncCommWord ++ v) := by
  simp only [app]
  simp [ev, puncCommWord, ps, comm]

def pMap (x y : H) : Quot PuncTorusRel →* H :=
  liftQ (ps x y) (by
    intro u v h
    cases h with
    | cancel l r s => simp only [app]; simp [ev, psneg]
    | attach l r => exact att x y l r)

def wMap (x y : H) : Quot WedgeRel →* H :=
  liftQ (sg x y) (by
    intro u v h
    cases h with
    | cancel l r s => simp only [app]; simp [ev, sgneg])

def tMap (x y : H) (e : comm x y = 1) : Quot TorusRel →* H :=
  liftQ (ps x y) (by
    intro u v h
    cases h with
    | cancel l r s => simp only [app]; simp [ev, psneg]
    | attach l r => exact att x y l r
    | fillPuncture l r => simp only [app]; simp [ev, ps, e])

noncomputable section

abbrev W := Quot WedgeRel
abbrev P := Quot PuncTorusRel
abbrev T := Quot TorusRel

def wa : W := Quot.mk _ [⟨.a,true⟩]
def wb : W := Quot.mk _ [⟨.b,true⟩]

theorem extW (f g : W →* H) (ha : f wa = g wa) (hb : f wb = g wb) :
    ∀ w, f w = g w := by
  apply extQ
  rintro ⟨k,t⟩
  have pos : f (Quot.mk WedgeRel [⟨k,true⟩]) = g (Quot.mk WedgeRel [⟨k,true⟩]) := by
    cases k
    · exact ha
    · exact hb
  cases t
  · have e : Quot.mk WedgeRel [⟨k,false⟩] = (Quot.mk WedgeRel [⟨k,true⟩])⁻¹ :=
      qneg (R := WedgeRel) ⟨k,true⟩
    rw [e,map_inv,map_inv,pos]
  · exact pos

variable (S : List SignedPuncGen → List SignedPuncGen → Prop)
def gen (k : PuncGen) : Quot S := Quot.mk S [⟨k,true⟩]

class Attached extends Rules S where
  negEq : ∀ s, Rules.flipG (R := S) s = s.neg
  boundary : S [⟨.c,true⟩] puncCommWord

instance : Attached PuncTorusRel where
  negEq _ := rfl
  boundary := PuncTorusRel.attach [] []

instance : Attached TorusRel where
  negEq _ := rfl
  boundary := TorusRel.attach [] []

variable [Attached S]

theorem negGen (k) : Quot.mk S [⟨k,false⟩] = (gen S k)⁻¹ := by
  have h := qneg (R := S) ⟨k,true⟩
  rw [Attached.negEq] at h
  exact h

theorem boundaryEq : gen S .c = comm (gen S .a) (gen S .b) := by
  unfold comm
  rw [← negGen, ← negGen]
  exact Quot.sound (Attached.boundary (S := S))

theorem extP (f g : Quot S →* H) (ha : f (gen S .a) = g (gen S .a))
    (hb : f (gen S .b) = g (gen S .b)) : ∀ w, f w = g w := by
  apply extQ
  rintro ⟨k,t⟩
  have pos : f (gen S k) = g (gen S k) := by
    cases k
    · exact ha
    · exact hb
    · rw [boundaryEq]; simp only [comm, map_mul, map_inv, ha, hb]
  cases t
  · rw [negGen, map_inv, map_inv, pos]
  · exact pos

def pa := gen PuncTorusRel .a
def pb := gen PuncTorusRel .b
def ta := gen TorusRel .a
def tb := gen TorusRel .b

theorem pA (x y : H) : pMap x y pa = x := mul_one x
theorem pB (x y : H) : pMap x y pb = y := mul_one y
theorem wA (x y : H) : wMap x y wa = x := mul_one x
theorem wB (x y : H) : wMap x y wb = y := mul_one y

def pw : P ≃* W := MonoidHom.toMulEquiv (pMap wa wb) (wMap pa pb)
  (MonoidHom.ext <| extP PuncTorusRel ((wMap pa pb).comp (pMap wa wb)) (MonoidHom.id P)
    (by change wMap pa pb (pMap wa wb pa) = pa; rw [pA,wA])
    (by change wMap pa pb (pMap wa wb pb) = pb; rw [pB,wB]))
  (MonoidHom.ext <| extW ((pMap wa wb).comp (wMap pa pb)) (MonoidHom.id W)
    (by simp [pA,wA]) (by simp [pB,wB]))

def pf : P ≃* FreeWord := MonoidHom.toMulEquiv (pMap freeGenA freeGenB) (liftF pa pb)
  (MonoidHom.ext <| extP PuncTorusRel ((liftF pa pb).comp (pMap freeGenA freeGenB)) (MonoidHom.id P)
    (by change liftF pa pb (pMap freeGenA freeGenB pa) = pa; rw [pA,liftA])
    (by change liftF pa pb (pMap freeGenA freeGenB pb) = pb; rw [pB,liftB]))
  (MonoidHom.ext <| extF ((pMap freeGenA freeGenB).comp (liftF pa pb)) (MonoidHom.id FreeWord)
    (by simp [pA,liftA]) (by simp [pB,liftB]))

theorem filled : gen TorusRel .c = 1 := Quot.sound (TorusRel.fillPuncture [] [])

theorem tc : Commute ta tb := by
  have h : comm ta tb = 1 := (boundaryEq TorusRel).symm.trans filled
  unfold comm at h
  have e := congrArg (fun z => z * (tb * ta)) h
  change ta * tb = tb * ta
  simpa [mul_assoc] using e

abbrev Z := Multiplicative ℤ
abbrev D := Z × Z
def da : D := (Multiplicative.ofAdd 1,1)
def db : D := (1,Multiplicative.ofAdd 1)

def td : T →* D := tMap da db (by unfold comm; simp)

def dt : D →* T where
  toFun z := ta ^ z.1.toAdd * tb ^ z.2.toAdd
  map_one' := by simp
  map_mul' u v := by
    change ta ^ (u.1.toAdd + v.1.toAdd) * tb ^ (u.2.toAdd + v.2.toAdd) = _
    rw [zpow_add, zpow_add]
    exact (tc.zpow_zpow v.1.toAdd u.2.toAdd).mul_mul_mul_comm _ _

theorem tdA : td ta = da := mul_one da
theorem tdB : td tb = db := mul_one db
theorem dtA : dt da = ta := by simp [dt, da]
theorem dtB : dt db = tb := by simp [dt, db]

theorem extD (f g : D →* H) (ha : f da = g da) (hb : f db = g db) : f = g := by
  have l : f.comp (MonoidHom.inl Z Z) = g.comp (MonoidHom.inl Z Z) :=
    MonoidHom.ext_mint ha
  have r : f.comp (MonoidHom.inr Z Z) = g.comp (MonoidHom.inr Z Z) :=
    MonoidHom.ext_mint hb
  apply MonoidHom.ext
  rintro ⟨x,y⟩
  have h : f (x,1) = g (x,1) := DFunLike.congr_fun l x
  have k : f (1,y) = g (1,y) := DFunLike.congr_fun r y
  rw [show (x,y) = (x,1) * (1,y) from by simp, map_mul, map_mul, h, k]

def tor : T ≃* D := MonoidHom.toMulEquiv td dt
  (MonoidHom.ext <| extP TorusRel (dt.comp td) (MonoidHom.id T)
    (by change dt (td ta) = ta; rw [tdA,dtA])
    (by change dt (td tb) = tb; rw [tdB,dtB]))
  (extD _ _ (by simp [dtA,tdA]) (by simp [dtB,tdB]))

def grp (B : Type) [Group B] : Grp :=
  ⟨B, (· * ·), 1, Inv.inv, mul_assoc, one_mul, mul_one, inv_mul_cancel, mul_inv_cancel⟩

def hom {B : Type} [Group B] (f : B →* H) : GrpHom (grp B) (grp H) :=
  ⟨f, map_one f, map_mul f⟩

def iso {B : Type} [Group B] (f : B ≃* H) : GrpIso (grp B) (grp H) :=
  ⟨hom f.toMonoidHom, hom f.symm.toMonoidHom, f.symm_apply_apply, f.apply_symm_apply⟩

theorem loop : LoopGrp A R (grp (Quot R)) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem free : FreeWordGrp (grp FreeWord) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩

abbrev asGroup (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul_cancel

def powers (x : FreeWord) : Z →* FreeWord where
  toFun n := x ^ n.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

theorem pow1 (x) : powers x (Multiplicative.ofAdd 1) = x := zpow_one _

theorem universal : IsFreeProductZZ (grp FreeWord) (hom (powers freeGenA)) (hom (powers freeGenB)) := by
  intro G l r
  let inst := asGroup G
  let L : Z →* G.Carrier := ⟨⟨l.toFun,l.map_one⟩,l.map_mul⟩
  let J : Z →* G.Carrier := ⟨⟨r.toFun,r.map_one⟩,r.map_mul⟩
  let i := Multiplicative.ofAdd (1 : ℤ)
  let f := liftF (L i) (J i)
  have a1 : f freeGenA = L i := liftA _ _
  have b1 : f freeGenB = J i := liftB _ _
  have hl : f.comp (powers freeGenA) = L := by
    apply MonoidHom.ext_mint
    rw [MonoidHom.comp_apply, pow1]; exact a1
  have hr : f.comp (powers freeGenB) = J := by
    apply MonoidHom.ext_mint
    rw [MonoidHom.comp_apply, pow1]; exact b1
  refine ⟨hom f, ⟨fun n => DFunLike.congr_fun hl n, fun n => DFunLike.congr_fun hr n⟩, ?_⟩
  intro p h k
  let g : FreeWord →* G.Carrier := ⟨⟨p.toFun,p.map_one⟩,p.map_mul⟩
  apply extF g f
  · rw [a1, ← pow1 freeGenA]; exact h (1 : ℤ)
  · rw [b1, ← pow1 freeGenB]; exact k (1 : ℤ)

theorem noncomm : pa * pb ≠ pb * pa := by
  intro e
  have h := congrArg (pMap freeGenA freeGenB) e
  rw [map_mul,map_mul,pA,pB] at h
  have k := congrArg (fun w : FreeWord => w.val) h
  change [SignedGen.mk .a true, ⟨.b,true⟩] = [⟨.b,true⟩,⟨.a,true⟩] at k
  contradiction

theorem distinct : ¬ Nonempty (GrpIso (grp P) (grp T)) := by
  rintro ⟨f⟩
  apply noncomm
  have h (x y : T) : x * y = y * x := by
    apply tor.injective
    rw [map_mul,map_mul,mul_comm]
  apply Function.LeftInverse.injective (show Function.LeftInverse f.invHom.toFun f.toHom.toFun from f.left_inv)
  exact (f.toHom.map_mul pa pb).trans ((h (f.toHom.toFun pa) (f.toHom.toFun pb)).trans
    (f.toHom.map_mul pb pa).symm)

theorem pc : pMap freeGenA freeGenB puncBoundaryLoop = freeCommAB := by
  change comm freeGenA freeGenB * 1 = freeCommAB
  rw [mul_one]
  rfl

end
end OMA.Aux_mo_279637

open OMA.S_mo_279637 OMA.Aux_mo_279637 in
theorem OMA.solution : type_of% @OMA.S_mo_279637.main := by
  refine ⟨grp FreeWord, grp W, grp P, grp T, free, loop, loop, loop, ?_, ⟨iso pw⟩,
    ?_, noncomm, ⟨iso tor⟩, distinct⟩
  · exact ⟨hom (powers freeGenA), hom (powers freeGenB), pow1 _, pow1 _, universal⟩
  · refine ⟨iso pf, pA _ _, pB _ _, pc, ?_⟩
    intro e
    have h := congrArg (fun w : FreeWord => w.val) e
    change freeCommAB.val = [] at h
    contradiction
