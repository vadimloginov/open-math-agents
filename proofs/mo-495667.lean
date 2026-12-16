import OMAStatements.S_mo_495667
import Mathlib

-- Problem: mo-495667
-- Upstream: https://mathoverflow.net/questions/495667
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_495667
open OMA.S_mo_495667
noncomputable section
local instance cr (R : CRing) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.neg_add R.mul_assoc R.mul_comm
    R.one_mul R.left_distrib

def pack (X : Type) [CommRing X] : CRing :=
  ⟨X, 0, 1, (· + ·), Neg.neg, (· * ·), add_assoc, add_comm, zero_add,
    neg_add_cancel, mul_assoc, mul_comm, one_mul, mul_add⟩

variable {R T U : CRing}
def rh (f : CRingHom R T) : R.Carrier →+* T.Carrier :=
  { toFun := f.toFun, map_zero' := f.map_zero, map_one' := f.map_one,
    map_add' := f.map_add, map_mul' := f.map_mul }

def comp (f : CRingHom T U) (g : CRingHom R T) : CRingHom R U :=
  ⟨fun x => f.toFun (g.toFun x), by rw [g.map_zero,f.map_zero],
    by rw [g.map_one,f.map_one], fun x y => by rw [g.map_add,f.map_add],
    fun x y => by rw [g.map_mul,f.map_mul]⟩

def fg (R : CRing) (l : List R.Carrier) : S_mo_495667.Ideal R where
  mem := InFGIdeal R l
  zero_mem := .zero
  add_mem := by
    intro a b ha hb
    induction ha with
    | zero => rwa [R.zero_add]
    | add_mul c g x hg _ ih =>
      rw [R.add_assoc]
      exact .add_mul c g _ hg ih
  mul_mem_left := by
    intro d a ha
    induction ha with
    | zero => change InFGIdeal R l (d * 0); rw [mul_zero]; exact .zero
    | add_mul c g x hg _ ih =>
      rw [R.left_distrib, ← R.mul_assoc]
      exact .add_mul _ _ _ hg ih

def mi (I : S_mo_495667.Ideal R) : _root_.Ideal R.Carrier where
  carrier := {x | I.mem x}
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' c _ := I.mul_mem_left c

def qr (I : S_mo_495667.Ideal R) := pack (R.Carrier ⧸ mi I)
def qp (I : S_mo_495667.Ideal R) : CRingHom R (qr I) :=
  let p := Ideal.Quotient.mk (mi I)
  ⟨p, map_zero p, map_one p, map_add p, map_mul p⟩

lemma qspec (I : S_mo_495667.Ideal R) : IsQuotRing R I (qr I) (qp I) :=
  ⟨Ideal.Quotient.mk_surjective (I := mi I), fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

def desc (I : S_mo_495667.Ideal R) (f : CRingHom R T)
    (h : ∀ x, I.mem x → f.toFun x = T.zero) : CRingHom (qr I) T :=
  let p := Ideal.Quotient.lift (mi I) (rh f) h
  ⟨p, map_zero p, map_one p, map_add p, map_mul p⟩

local instance po (J : DirectedPoset) : Preorder J.Idx where
  le := J.le
  le_refl := J.le_refl
  le_trans _ _ _ := J.le_trans
local instance ne (J : DirectedPoset) : Nonempty J.Idx := ⟨J.base⟩
local instance dr (J : DirectedPoset) : IsDirectedOrder J.Idx :=
  ⟨fun i j => ⟨J.upper i j,J.le_upper_left i j,J.le_upper_right i j⟩⟩

lemma col :

     ∀ {J : DirectedPoset} (S : DirectedRingSys J),
        ∃ (A : CRing) (inMap : ∀ i : J.Idx, CRingHom (S.ring i) A),
          IsColimitRing S A inMap ∧
          ∀ (T : CRing) (f : ∀ i : J.Idx, CRingHom (S.ring i) T),
            (∀ {i j : J.Idx} (h : J.le i j) (x : (S.ring i).Carrier),
              (f j).toFun ((S.trans h).toFun x) = (f i).toFun x) →
            ∃ g : CRingHom A T,
              (∀ (i : J.Idx) (x : (S.ring i).Carrier),
                g.toFun ((inMap i).toFun x) = (f i).toFun x) ∧
              ∀ g' : CRingHom A T,
                (∀ (i : J.Idx) (x : (S.ring i).Carrier),
                  g'.toFun ((inMap i).toFun x) = (f i).toFun x) →
                ∀ a : A.Carrier, g'.toFun a = g.toFun a := by
  intro J S
  let G := fun i => (S.ring i).Carrier
  let F : ∀ i j : J.Idx, i ≤ j → G i →+* G j := fun _ _ h => rh (S.trans h)
  let : DirectedSystem G (fun i j h => F i j h) :=
    ⟨fun i => S.trans_id i, fun _ _ _ => S.trans_comp⟩
  let D := Ring.DirectLimit G (F · · ·)
  let p := Ring.DirectLimit.of G (F · · ·)
  let P : ∀ i, CRingHom (S.ring i) (pack D) := fun i =>
    ⟨p i, map_zero _, map_one _, map_add _, map_mul _⟩
  have sur : ∀ z : D, ∃ i x, p i x = z := Ring.DirectLimit.exists_of
  refine ⟨pack D,P,⟨?_,sur,?_⟩,?_⟩
  · intro i j h x
    exact Ring.DirectLimit.of_f (G := G) (f := (F · · ·)) h x
  · intro i j x y e
    have eq := congrArg (Ring.DirectLimit.ringEquiv G F) (show p i x = p j y from e)
    unfold p at eq
    rw [Ring.DirectLimit.ringEquiv_of,Ring.DirectLimit.ringEquiv_of] at eq
    exact Quotient.exact eq
  · intro T f hf
    let g := fun i => rh (f i)
    have hg : ∀ i j h x, g j (F i j h x) = g i x := fun _ _ h => hf h
    let L := Ring.DirectLimit.lift G (F · · ·) T.Carrier g hg
    have hl : ∀ i x, L (p i x) = g i x := Ring.DirectLimit.lift_of _ g hg
    refine ⟨⟨L,map_zero L,map_one L,map_add L,map_mul L⟩,hl,?_⟩
    intro w hw z
    obtain ⟨i,x,rfl⟩ := sur z
    exact (hw i x).trans (hl i x).symm

lemma fmap (f : CRingHom R T) {l : List R.Carrier} {k : List T.Carrier}
    (e : l.map f.toFun = k) {x} (hx : InFGIdeal R l x) :
    InFGIdeal T k (f.toFun x) := by
  subst k
  induction hx with
  | zero => rw [f.map_zero]; exact .zero
  | add_mul c g x hg _ ih =>
    rw [f.map_add,f.map_mul]
    exact .add_mul _ _ _ (List.mem_map_of_mem hg) ih

variable {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
  {p : ∀ i, CRingHom (S.ring i) A}

lemma chain (S : DirectedRingSys J) {i j k} (h : J.le i j) (u : J.le j k)
    (l : List (S.ring i).Carrier) :
    (l.map (S.trans h).toFun).map (S.trans u).toFun =
      l.map (S.trans (J.le_trans h u)).toFun := by
  rw [List.map_map]
  exact congrArg (fun f => l.map f) (funext (S.trans_comp h u))

lemma cmap (C : IsColimitRing S A p) {i j} (h : J.le i j)
    (l : List (S.ring i).Carrier) :
    (l.map (S.trans h).toFun).map (p j).toFun = l.map (p i).toFun := by
  rw [List.map_map]
  exact congrArg (fun f => l.map f) (funext (C.compat h))

lemma stage (C : IsColimitRing S A p) {i} (l : List (S.ring i).Carrier)
    {z} (hz : InFGIdeal A (l.map (p i).toFun) z) :
    ∃ (j : J.Idx) (h : J.le i j) (y : (S.ring j).Carrier),
      InFGIdeal (S.ring j) (l.map (S.trans h).toFun) y ∧ (p j).toFun y = z := by
  induction hz with
  | zero => exact ⟨i,J.le_refl i,_,.zero,(p i).map_zero⟩
  | add_mul c g x hg _ ih =>
    obtain ⟨j,h,y,hy,rfl⟩ := ih
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨k,b,rfl⟩ := C.surj c
    let u := J.le_upper_left j k
    let v := J.le_upper_right j k
    let w := J.le_trans h u
    refine ⟨_,w,_,.add_mul ((S.trans v).toFun b) ((S.trans w).toFun a) _
      (List.mem_map_of_mem ha) (fmap _ (chain S h u l) hy),?_⟩
    rw [CRingHom.map_add, CRingHom.map_mul,C.compat v,C.compat w,C.compat u]

lemma eventual (C : IsColimitRing S A p) {i} (l : List (S.ring i).Carrier)
    (x : (S.ring i).Carrier) (hx : InFGIdeal A (l.map (p i).toFun) ((p i).toFun x)) :
    ∃ j, ∃ _ : J.le i j, ∀ k, J.le j k → ∀ h : J.le i k,
      InFGIdeal (S.ring k) (l.map (S.trans h).toFun) ((S.trans h).toFun x) := by
  obtain ⟨j,h,y,hy,e⟩ := stage C l hx
  obtain ⟨r,u,v,eq⟩ := C.ker_eq y x e
  refine ⟨r,v,?_⟩
  intro k w t
  have E := congrArg (S.trans w).toFun eq
  rw [S.trans_comp,S.trans_comp] at E
  rw [← E]
  exact fmap _ (chain S h (J.le_trans u w) l) hy

lemma lifts (C : IsColimitRing S A p) {B : Type} [Finite B] (f : B → A.Carrier) :
    ∃ (i : J.Idx) (g : B → (S.ring i).Carrier), ∀ b, (p i).toFun (g b) = f b := by
  choose i x hx using fun b => C.surj (f b)
  obtain ⟨j,h⟩ := Finite.exists_le i
  exact ⟨j,fun b => (S.trans (h b)).toFun (x b), fun b =>
    (C.compat (h b) _).trans (hx b)⟩

lemma diff (f : CRingHom R T) (x y : R.Carrier) :
    f.toFun x = f.toFun y ↔ f.toFun (R.add x (R.neg y)) = T.zero := by
  change rh f x = rh f y ↔ rh f (x + -y) = 0
  rw [map_add,map_neg,← sub_eq_add_neg,sub_eq_zero]

lemma tailQ (C : IsColimitRing S A p) {I : S_mo_495667.Ideal A} {Q : CRing}
    {proj : CRingHom A Q} (H : IsQuotRing A I Q proj)
    (i1 : J.Idx) (gens1 : List (S.ring i1).Carrier)
    (E : ∀ x, I.mem x ↔ InFGIdeal A (gens1.map (p i1).toFun) x) :
        ∃ (QS : DirectedRingSys (tailPoset J i1))
          (qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (QS.ring t))
          (qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q),
          (∀ (t : (tailPoset J i1).Idx) (Ii : S_mo_495667.Ideal (S.ring t.val)),
            (∀ x, Ii.mem x ↔ InFGIdeal (S.ring t.val) (gens1.map (S.trans t.property).toFun) x) →
            IsQuotRing (S.ring t.val) Ii (QS.ring t) (qProj t)) ∧
          (∀ (t : (tailPoset J i1).Idx) (x : (S.ring t.val).Carrier),
            (qIn t).toFun ((qProj t).toFun x) = proj.toFun ((p t.val).toFun x)) ∧
          IsColimitRing QS Q qIn := by
  let B := tailPoset J i1
  let L := fun t : B.Idx => gens1.map (S.trans t.property).toFun
  let K := fun t : B.Idx => fg (S.ring t.val) (L t)
  let tr : ∀ {t u : B.Idx}, B.le t u → CRingHom (qr (K t)) (qr (K u)) :=
    fun {t u} h => desc (K t) (comp (qp (K u)) (S.trans h)) fun x hx =>
      ((qspec (K u)).ker_iff _).mpr (fmap (S.trans h) (chain S t.property h gens1) hx)
  have trp {t u : B.Idx} (h : B.le t u) (x) :
      (tr h).toFun ((qp (K t)).toFun x) = (qp (K u)).toFun ((S.trans h).toFun x) := rfl
  let D : DirectedRingSys B := {
    ring := fun t => qr (K t)
    trans := @tr
    trans_id := by
      intro t y
      obtain ⟨x,rfl⟩ := (qspec (K t)).surj y
      rw [trp]
      exact congrArg (qp (K t)).toFun (S.trans_id _ _)
    trans_comp := by
      intro t u v h k y
      obtain ⟨x,rfl⟩ := (qspec (K t)).surj y
      rw [trp,trp,trp]
      exact congrArg (qp (K v)).toFun (S.trans_comp h k x) }
  let q : ∀ t : B.Idx, CRingHom (D.ring t) Q := fun t =>
    desc (K t) (comp proj (p t.val)) fun x hx =>
      (H.ker_iff _).mpr ((E _).mpr (fmap (p t.val) (cmap C t.property gens1) hx))
  have eq (t : B.Idx) (x) :
      (q t).toFun ((qp (K t)).toFun x) = proj.toFun ((p t.val).toFun x) := rfl
  have compat {t u : B.Idx} (h : B.le t u) (y) :
      (q u).toFun ((tr h).toFun y) = (q t).toFun y := by
    obtain ⟨x,rfl⟩ := (qspec (K t)).surj y
    rw [trp,eq,eq,C.compat h]
  refine ⟨D,fun t => qp (K t),q,?_,eq,⟨@compat,?_,?_⟩⟩
  · intro t Ii hi
    exact ⟨(qspec (K t)).surj, fun x => ((qspec (K t)).ker_iff x).trans (hi x).symm⟩
  · intro z
    obtain ⟨a,rfl⟩ := H.surj z
    obtain ⟨i,x,rfl⟩ := C.surj a
    let t : B.Idx := ⟨J.upper i i1,J.le_upper_right i i1⟩
    refine ⟨t,(qp (K t)).toFun ((S.trans (J.le_upper_left i i1)).toFun x),?_⟩
    rw [eq,C.compat]
  · intro t u a b hab
    let v := B.upper t u
    let h := B.le_upper_left t u
    let k := B.le_upper_right t u
    obtain ⟨x,ex⟩ := (qspec (K v)).surj ((tr h).toFun a)
    obtain ⟨y,ey⟩ := (qspec (K v)).surj ((tr k).toFun b)
    have e : proj.toFun ((p v.val).toFun x) = proj.toFun ((p v.val).toFun y) := by
      rw [← eq,← eq,ex,ey,compat,compat,hab]
    let r := S.ring v.val
    have hz : InFGIdeal A ((L v).map (p v.val).toFun)
        ((p v.val).toFun (r.add x (r.neg y))) := by
      unfold L
      rw [cmap C,← E,← H.ker_iff]
      exact (diff (comp proj (p v.val)) x y).mp e
    obtain ⟨j,w,hw⟩ := eventual C (L v) _ hz
    let z : B.Idx := ⟨j,J.le_trans v.property w⟩
    have wz : B.le v z := w
    refine ⟨z,B.le_trans h wz,B.le_trans k wz,?_⟩
    rw [← D.trans_comp h wz,← D.trans_comp k wz]
    change (tr wz).toFun ((tr h).toFun a) = (tr wz).toFun ((tr k).toFun b)
    rw [← ex,← ey,trp,trp]
    apply (diff (comp (qp (K z)) (S.trans w)) x y).mpr
    apply ((qspec (K z)).ker_iff _).mpr
    have hz' := hw j (J.le_refl j) w
    unfold L at hz'
    rw [chain] at hz'
    exact hz'

lemma sumMap (f : CRingHom R T) (n) (x : Fin n → R.Carrier) :
    f.toFun (ringSum R n x) = ringSum T n (fun i => f.toFun (x i)) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => rw [ringSum,f.map_add,ih,ringSum]

lemma powMap (f : CRingHom R T) (x) (n) :
    f.toFun (ringPow R x n) = ringPow T (f.toFun x) n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih => rw [ringPow,f.map_mul,ih,ringPow]

lemma negMap (f : CRingHom R T) (x) :
    f.toFun (R.neg x) = T.neg (f.toFun x) := map_neg (rh f) x

abbrev DataIdx (n s m : Nat) := Fin n ⊕ Fin s ⊕ Fin s ⊕ Fin s × Fin m × Fin n
abbrev EqIdx (n s : Nat) := Option (Fin s × Fin n × Fin n)
variable {n s m : Nat}
def gl (d : DataIdx n s m → R.Carrier) := List.ofFn (fun a : Fin n => d (.inl a))

def expr (D : Fin m → RingDeriv R) (N : Fin s → Nat)
    (d : DataIdx n s m → R.Carrier) : EqIdx n s → R.Carrier
  | none => R.add (ringSum R s (fun a =>
      R.mul (d (.inr (.inr (.inl a)))) (d (.inr (.inl a))))) (R.neg R.one)
  | some (a,i,c) => R.add
      (ringSum R m (fun b => R.mul ((D b).toFun (d (.inl i)))
        (d (.inr (.inr (.inr (a,b,c)))))))
      (R.neg (if i.val = c.val then ringPow R (d (.inr (.inl a))) (N a) else R.zero))

lemma exprMap (f : CRingHom R T) (D : Fin m → RingDeriv R) (D' : Fin m → RingDeriv T)
    (e : ∀ b x, (D' b).toFun (f.toFun x) = f.toFun ((D b).toFun x))
    (N : Fin s → Nat) (d : DataIdx n s m → R.Carrier) (a : EqIdx n s) :
    f.toFun (expr D N d a) = expr D' N (f.toFun ∘ d) a := by
  rcases a with _ | ⟨a,i,c⟩
  · simp only [expr,f.map_add,sumMap,f.map_mul,negMap,f.map_one,Function.comp_apply]
  · simp only [expr,f.map_add,sumMap,f.map_mul,negMap,Function.comp_apply,e]
    split <;> simp only [powMap,f.map_zero]

lemma glMap (f : CRingHom R T) (d : DataIdx n s m → R.Carrier) :
    (gl (R := R) d).map f.toFun = gl (R := T) (f.toFun ∘ d) := List.map_ofFn

lemma realize (D : Fin m → RingDeriv R) (N : Fin s → Nat)
    (d : DataIdx n s m → R.Carrier)
    (H : ∀ a, InFGIdeal R (gl (R := R) d) (expr D N d a)) :
    ZariskiJacobianSmooth R m D (gl (R := R) d) := by
  have len : (gl (R := R) d).length = n := List.length_ofFn
  refine ⟨s,fun a => d (.inr (.inl a)),fun a => d (.inr (.inr (.inl a))),N,
    fun a b c => d (.inr (.inr (.inr (a,b,Fin.cast len c)))),H none,?_⟩
  intro a i c
  have get : (gl (R := R) d).get i = d (.inl (Fin.cast len i)) := by
    cases i
    simp [gl,List.get_eq_getElem]
    rfl
  rw [get]
  exact H (some (a,Fin.cast len i,Fin.cast len c))

lemma smooth (C : IsColimitRing S A p) (DS : CompatDerivSys S A p m)
    (l : List A.Carrier) (H : ZariskiJacobianSmooth A m DS.derivLim l) :
    ∃ (j : J.Idx) (g : List (S.ring j).Carrier), g.map (p j).toFun = l ∧
      ∀ k (h : J.le j k), ZariskiJacobianSmooth (S.ring k) m (DS.derivAt k)
        (g.map (S.trans h).toFun) := by
  obtain ⟨s,h,u,N,M,hc,hm⟩ := H
  let d : DataIdx l.length s m → A.Carrier :=
    Sum.elim l.get (Sum.elim h (Sum.elim u (fun x => M x.1 x.2.1 x.2.2)))
  have ed : gl (R := A) d = l := List.ofFn_get l
  have HD : ∀ a, InFGIdeal A l (expr DS.derivLim N d a) := by
    rintro (_ | ⟨a,i,c⟩)
    · exact hc
    · exact hm a i c
  obtain ⟨i,b,hb⟩ := lifts C d
  have be : (p i).toFun ∘ b = d := funext hb
  let g := gl (R := S.ring i) b
  have ge : g.map (p i).toFun = l := by rw [glMap,be,ed]
  have ev (a : EqIdx l.length s) := eventual C g (expr (DS.derivAt i) N b a)
    (by rw [ge,exprMap _ _ _ (DS.comm_in i),be]; exact HD a)
  choose r hr he using ev
  obtain ⟨j,hj⟩ := Finite.exists_le r
  let v := J.le_upper_left i j
  refine ⟨_,g.map (S.trans v).toFun,(cmap C v g).trans ge,?_⟩
  intro k w
  let t := J.le_trans v w
  rw [chain]
  unfold g
  rw [glMap]
  apply realize _ N
  intro a
  have ha := he a k (J.le_trans (hj a) (J.le_trans (J.le_upper_right i j) w)) t
  unfold g at ha
  rw [glMap,exprMap _ _ _ (DS.comm_trans t)] at ha
  exact ha

lemma exampleRing :
    (∃ (S : DirectedRingSys natDirectedPoset)
       (A : CRing) (inMap : ∀ i : Nat, CRingHom (S.ring i) A)
       (DS : CompatDerivSys S A inMap 1)
       (g : A.Carrier),
      IsColimitRing S A inMap ∧
      g ≠ A.zero ∧
      ZariskiJacobianSmooth A 1 DS.derivLim [g]) := by
  let Z := pack ℤ
  let f : CRingHom Z Z := ⟨id,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  let S : DirectedRingSys natDirectedPoset :=
    ⟨fun _ => Z,fun _ => f,fun _ _ => rfl,fun _ _ _ => rfl⟩
  let D : RingDeriv Z := ⟨fun _ => 0,fun _ _ => (add_zero (0 : ℤ)).symm,
    fun x y => by change (0 : Z.Carrier) = x * 0 + 0 * y; simp⟩
  let DS : CompatDerivSys S Z (fun _ => f) 1 :=
    ⟨fun _ _ => D,fun _ => D,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  refine ⟨S,Z,fun _ => f,DS,Z.one,⟨fun _ _ => rfl,fun a => ⟨(0 : Nat),a,rfl⟩,?_⟩,
    one_ne_zero (α := ℤ),0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,?_,fun a => Fin.elim0 a⟩
  · intro i j x y e
    exact ⟨Nat.max i j,Nat.le_max_left _ _,Nat.le_max_right _ _,e⟩
  · have all (x : Z.Carrier) : InFGIdeal Z [Z.one] x := by
      have h := InFGIdeal.add_mul (R := Z) (gens := [Z.one]) x Z.one Z.zero
        (by simp) .zero
      rw [Z.mul_comm,Z.one_mul,Z.add_comm,Z.zero_add] at h
      exact h
    exact all _

end
end OMA.Aux_mo_495667

open OMA.Aux_mo_495667 OMA.S_mo_495667

theorem OMA.solution : type_of% @OMA.S_mo_495667.main := by
  refine ⟨⟨fun R l => ⟨fg R l,fun _ => Iff.rfl⟩,?_,@col⟩,?_,?_,exampleRing⟩
  · intro R I
    refine ⟨qr I,qp I,qspec I,?_⟩
    intro T f hf
    refine ⟨desc I f hf,fun _ => rfl,?_⟩
    intro g hg y
    obtain ⟨x,rfl⟩ := (qspec I).surj y
    exact hg x
  · intro J S A p l I Q proj C E H
    obtain ⟨i,b,hb⟩ := lifts C l.get
    have e : (List.ofFn b).map (p i).toFun = l := by
      rw [List.map_ofFn,show (p i).toFun ∘ b = l.get from funext hb,List.ofFn_get]
    refine ⟨i,List.ofFn b,e,?_⟩
    intro j h
    have hq := tailQ C H j ((List.ofFn b).map (S.trans h).toFun)
      (by rw [cmap C,e]; exact E)
    simp only [chain] at hq
    exact hq
  · intro J S A p m DS l I Q proj C E H hs
    obtain ⟨i,b,hb,hm⟩ := smooth C DS l hs
    exact ⟨i,b,hb,hm,tailQ C H i b (by rw [hb]; exact E)⟩
