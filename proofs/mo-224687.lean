import OMAStatements.S_mo_224687
import Mathlib

-- Problem: mo-224687
-- Upstream: https://mathoverflow.net/questions/224687
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_224687
open OMA.S_mo_224687
variable {C : AbCat} {M N D : C.Obj}

lemma az {X Y : C.Obj} (f : C.Hom X Y) : C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

lemma selfAdd (C : AbCat) (M : C.Obj) : InAdd C M M :=
  ⟨1, C.inl M C.zeroObj, C.fst M C.zeroObj, C.fst_inl _ _⟩

lemma liftAdd (f : C.Hom D N) (h : ∀ g : C.Hom M N, ∃ t, C.comp f t = g)
    {W : C.Obj} (g : C.Hom W N) (hw : InAdd C M W) : ∃ t, C.comp f t = g := by
  have aux : ∀ d, ∀ a : C.Hom (finPow C M d) N, ∃ t, C.comp f t = a := by
    intro d
    induction d with
    | zero =>
      intro a
      exact ⟨C.zero _ _, (C.comp_zero f).trans (C.from_zeroObj_unique a).symm⟩
    | succ d ih =>
      rw [finPow]
      intro a
      obtain ⟨x,hx⟩ := h (C.comp a (C.inl _ _))
      obtain ⟨y,hy⟩ := ih (C.comp a (C.inr _ _))
      refine ⟨C.add (C.comp x (C.fst _ _)) (C.comp y (C.snd _ _)), ?_⟩
      rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc f y, hx, hy,
        C.comp_assoc, C.comp_assoc, ← C.comp_add, C.biproduct_id, C.comp_id]
  obtain ⟨d,s,r,e⟩ := hw
  obtain ⟨t,ht⟩ := aux d (C.comp g r)
  exact ⟨C.comp t s, by rw [← C.comp_assoc,ht,C.comp_assoc,e,C.comp_id]⟩

lemma evalLift {d : Nat} (φ : Fin d → C.Hom M N) (c : Fin d → C.Hom M M) :
    ∃ t, C.comp (evalMor C φ) t = homSum C (fun i => C.comp (φ i) (c i)) := by
  induction d with
  | zero => exact ⟨C.zero _ _, C.comp_zero _⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih (fun i => φ i.succ) (fun i => c i.succ)
    rw [evalMor, homSum]
    refine ⟨C.add (C.comp (C.inl _ _) (c 0)) (C.comp (C.inr _ _) t), ?_⟩
    erw [C.add_comp, C.comp_assoc, C.comp_add, ← C.comp_assoc, C.fst_inl,
      C.id_comp, ← C.comp_assoc, C.fst_inr, C.zero_comp, az,
      C.comp_assoc, C.comp_add, ← C.comp_assoc, C.snd_inl, C.zero_comp,
      C.zero_add, ← C.comp_assoc (C.snd _ _), C.snd_inr, C.id_comp, ht]
    rfl

lemma extAdd (rig : Ext1Vanishes C M M) (h : InAdd C M D) : Ext1Vanishes C M D := by
  intro E u v he
  have aux : ∀ d, ∀ a : C.Hom D (finPow C M d), ∃ t, C.comp t u = a := by
    intro d
    induction d with
    | zero =>
      intro a
      exact ⟨C.zero _ _, (C.zero_comp u).trans (C.to_zeroObj_unique a).symm⟩
    | succ d ih =>
      rw [finPow]
      intro a
      obtain ⟨P,j,q,b,hj,hb,_,_⟩ := C.pushout_ses (C.comp (C.fst _ _) a) he
      obtain ⟨r,hr⟩ := rig hj
      obtain ⟨t,ht⟩ := ih (C.comp (C.snd _ _) a)
      refine ⟨C.add (C.comp (C.inl _ _) (C.comp r b)) (C.comp (C.inr _ _) t), ?_⟩
      rw [C.add_comp,C.comp_assoc,C.comp_assoc r,hb,← C.comp_assoc r,hr,C.id_comp,
        C.comp_assoc (C.inr _ _),ht,← C.comp_assoc,← C.comp_assoc (C.inr _ _),
        ← C.add_comp,C.biproduct_id,C.id_comp]
  obtain ⟨d,s,r,e⟩ := h
  obtain ⟨t,ht⟩ := aux d s
  exact ⟨C.comp r t, by rw [C.comp_assoc,ht,e]⟩

lemma kernelExt {K W : C.Obj} {i : C.Hom K D} {f : C.Hom D N} (hf : C.IsSES i f)
    (step : ∀ {P} {j : C.Hom D P} {q : C.Hom P W}, C.IsSES j q →
      ∀ p : C.Hom P N, C.comp p j = f → ∃ r, C.comp r j = C.id D ∧ C.comp f r = p) :
    Ext1Vanishes C W K := by
  intro E u v hu
  obtain ⟨P,j,q,a,hj,ha,_,hp⟩ := C.pushout_ses i hu
  obtain ⟨p,pj,pa⟩ := hp f (C.ses_comp_zero hf)
  obtain ⟨r,rj,fr⟩ := step hj p pj
  obtain ⟨t,ht⟩ := C.ses_ker_univ hf (C.comp r a) (by rw [← C.comp_assoc,fr,pa])
  exact ⟨t,C.ses_mono hf _ _ (by rw [← C.comp_assoc,ht,C.comp_assoc,ha,
    ← C.comp_assoc,rj,C.id_comp,C.comp_id])⟩

lemma rigidKer {K : C.Obj} {i : C.Hom K D} {f : C.Hom D N} (rig : Ext1Vanishes C M M)
    (hf : C.IsSES i f) (h : IsRightApprox C (InAdd C M) f) : Ext1Vanishes C M K := by
  apply kernelExt hf
  intro P j q hj p pj
  obtain ⟨r,hr⟩ := extAdd rig h.1 hj
  obtain ⟨s,_,hs⟩ := C.ses_retract_to_split hj r hr
  obtain ⟨t,ht⟩ := h.2 (C.comp p s) (selfAdd C M)
  refine ⟨C.add r (C.comp t q), ?_, ?_⟩
  · rw [C.add_comp,hr,C.comp_assoc,C.ses_comp_zero hj,C.comp_zero,az]
  · rw [C.comp_add,← C.comp_assoc f t,ht,← pj,C.comp_assoc,C.comp_assoc,
      ← C.comp_add,hs,C.comp_id]

lemma reduce {B : C.Obj} {f : C.Hom (C.biproduct D B) N}
    (h : IsRightApprox C (InAdd C M) f) (z : C.comp f (C.inr D B) = C.zero B N) :
    IsRightApprox C (InAdd C M) (C.comp f (C.inl D B)) ∧
    (IsRightMinimal f → IsIso (C.zero B C.zeroObj)) := by
  let e := C.comp (C.inl D B) (C.fst D B)
  have he : C.comp f e = f := by
    have a := congrArg (C.comp f) (C.biproduct_id D B)
    rw [C.comp_add,← C.comp_assoc f (C.inr _ _),z,C.zero_comp,az,C.comp_id] at a
    exact a
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨d,s,r,hr⟩ := h.1
    exact ⟨d,C.comp s (C.inl _ _),C.comp (C.fst _ _) r,by
      rw [C.comp_assoc,← C.comp_assoc r,hr,C.id_comp,C.fst_inl]⟩
  · intro W g hw
    obtain ⟨t,ht⟩ := h.2 g hw
    exact ⟨C.comp (C.fst _ _) t,by rw [← C.comp_assoc,C.comp_assoc f (C.inl _ _),he,ht]⟩
  · intro hm
    obtain ⟨r,hr,_⟩ := hm e he
    have a := congrArg (fun x => C.comp x (C.inr D B)) hr
    dsimp [e] at a
    rw [C.comp_assoc,C.comp_assoc,C.fst_inr,C.comp_zero,C.comp_zero,C.id_comp] at a
    exact ⟨C.zero _ _,by rw [C.comp_zero,← C.snd_inr D B,← a,C.comp_zero],
      (C.zero_comp _).trans (C.to_zeroObj_unique _).symm⟩


abbrev G (T : Type) [CommRing T] := ModuleCat.{0} T
variable {T : Type} [CommRing T]
abbrev H (X Y : G T) := X →ₗ[T] Y

def Seq {K E X : G T} (u : H K E) (v : H E X) :=
  Function.Injective u ∧ Function.Surjective v ∧
  ∀ x, v x = 0 ↔ ∃ k, u k = x

lemma kerLift {K E X W : G T} {u : H K E} {v : H E X} (h : Seq u v)
    (a : H W E) (ha : v.comp a = 0) : ∃ t : H W K, u.comp t = a := by
  have b : ∀ w, ∃ k, u k = a w := fun w => (h.2.2 _).mp (LinearMap.congr_fun ha w)
  choose t ht using b
  exact ⟨{ toFun := t
           map_add' := fun x y => h.1 (by rw [ht,map_add,map_add,ht,ht])
           map_smul' := fun c x => h.1 (by simp only [RingHom.id_apply,ht,map_smul]) },
    LinearMap.ext ht⟩

lemma splitSeq {K E X : G T} {u : H K E} {v : H E X} (h : Seq u v)
    (r : H E K) (hr : r.comp u = LinearMap.id) :
    ∃ s : H X E, v.comp s = LinearMap.id ∧ u.comp r + s.comp v = LinearMap.id := by
  let a : H E E := LinearMap.id - u.comp r
  have ha : LinearMap.ker v ≤ LinearMap.ker a := by
    intro x hx
    obtain ⟨k,rfl⟩ := (h.2.2 x).mp hx
    have e : r (u k) = k := LinearMap.congr_fun hr k
    change u k - u (r (u k)) = 0
    rw [e,sub_self]
  let b := v.quotKerEquivOfSurjective h.2.1
  let s := (LinearMap.ker v |>.liftQ a ha).comp b.symm.toLinearMap
  have hs (x : E) : s (v x) = x - u (r x) := by
    change (LinearMap.ker v |>.liftQ a ha) (b.symm (b (Submodule.Quotient.mk x))) = _
    rw [b.symm_apply_apply]
    rfl
  refine ⟨s,LinearMap.ext ?_,LinearMap.ext ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := h.2.1 y
    change v (s (v x)) = v x
    rw [hs,map_sub,(h.2.2 _).mpr ⟨_,rfl⟩,sub_zero]
  · intro x
    change u (r x) + s (v x) = x
    rw [hs,add_sub_cancel]

lemma pushSeq {K E X L : G T} {u : H K E} {v : H E X} (g : H K L) (h : Seq u v) :
    ∃ (P : G T) (j : H L P) (q : H P X) (a : H E P),
      Seq j q ∧ a.comp u = j.comp g ∧ q.comp a = v ∧
      ∀ {N : G T} (f : H L N), f.comp g = 0 →
        ∃ p : H P N, p.comp j = f ∧ p.comp a = 0 := by
  let R := LinearMap.range (u.prod (-g))
  let m := R.mkQ
  let j := m.comp (LinearMap.inr T E L)
  let a := m.comp (LinearMap.inl T E L)
  have rel (k : K) : m (u k,-g k) = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr ⟨k,rfl⟩
  have eq (k : K) : m (u k,0) = m (0,g k) := by
    rw [← sub_eq_zero,← map_sub]
    simpa using rel k
  have hv : R ≤ LinearMap.ker (v.comp (LinearMap.fst T E L)) := by
    rintro _ ⟨k,rfl⟩
    exact (h.2.2 _).mpr ⟨k,rfl⟩
  let q := R.liftQ _ hv
  have hq (x : E) (y : L) : q (m (x,y)) = v x := rfl
  refine ⟨ModuleCat.of T ((E × L) ⧸ R),j,q,a,⟨?_,?_,?_⟩,LinearMap.ext eq,rfl,?_⟩
  · intro x y he
    change m (0,x) = m (0,y) at he
    rw [← sub_eq_zero,← map_sub] at he
    obtain ⟨k,hk⟩ := (Submodule.Quotient.mk_eq_zero R).mp he
    have e : u k = 0 - 0 := congrArg Prod.fst hk
    have d : -g k = x - y := congrArg Prod.snd hk
    have ek : k = 0 := h.1 (by rw [e,sub_self,map_zero])
    exact sub_eq_zero.mp (by rw [← d,ek,map_zero,neg_zero])
  · intro x
    obtain ⟨y,hy⟩ := h.2.1 x
    exact ⟨m (y,0),hy⟩
  · intro z
    constructor
    · obtain ⟨⟨x,y⟩,rfl⟩ := Submodule.Quotient.mk_surjective R z
      intro hz
      obtain ⟨k,rfl⟩ := (h.2.2 x).mp hz
      refine ⟨g k + y, ?_⟩
      change j (g k + y) = m (u k,y)
      rw [map_add]
      change m (0,g k) + m (0,y) = _
      rw [← eq,← map_add]
      simp
    · rintro ⟨l,rfl⟩
      exact map_zero v
  · intro N f hf
    have hf' : R ≤ LinearMap.ker (f.comp (LinearMap.snd T E L)) := by
      rintro _ ⟨k,rfl⟩
      change f (-g k) = 0
      rw [map_neg,show f (g k) = 0 from LinearMap.congr_fun hf k,neg_zero]
    exact ⟨R.liftQ _ hf',rfl,LinearMap.ext fun _ => map_zero f⟩


noncomputable def groups (T : Type) [CommRing T] : AbCat where
  Obj := G T
  Hom := H
  id _ := LinearMap.id
  comp := LinearMap.comp
  zero _ _ := 0
  add := (· + ·)
  neg := (- ·)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  comp_zero f := LinearMap.ext fun _ => map_zero f
  zero_comp _ := rfl
  comp_add h f g := LinearMap.ext fun x => map_add h (f x) (g x)
  add_comp _ _ _ := rfl
  zeroObj := ModuleCat.of T PUnit
  to_zeroObj_unique _ := LinearMap.ext fun _ => Subsingleton.elim _ _
  from_zeroObj_unique f := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0,map_zero]; rfl
  biproduct X Y := ModuleCat.of T (X × Y)
  inl X Y := LinearMap.inl T X Y
  inr X Y := LinearMap.inr T X Y
  fst X Y := LinearMap.fst T X Y
  snd X Y := LinearMap.snd T X Y
  fst_inl _ _ := rfl
  snd_inr _ _ := rfl
  fst_inr _ _ := rfl
  snd_inl _ _ := rfl
  biproduct_id X Y := LinearMap.ext fun x => by
    change (x.1,(0 : Y)) + ((0 : X),x.2) = x
    simp
  IsSES := Seq
  ses_mono h _ _ _ e := LinearMap.ext fun x => h.1 (LinearMap.congr_fun e x)
  ses_epi h _ _ _ e := LinearMap.ext fun x => by
    obtain ⟨y,rfl⟩ := h.2.1 x
    exact LinearMap.congr_fun e y
  ses_comp_zero h := LinearMap.ext fun x => (h.2.2 _).mpr ⟨x,rfl⟩
  ses_ker_univ h _ a := kerLift h a
  pushout_ses g h := pushSeq g h
  ses_retract_to_split h r := splitSeq h r


lemma freeLift {X Y : G T} (f : H X Y) (hf : Function.Surjective f)
    (g : H (ModuleCat.of T T) Y) : ∃ t : H (ModuleCat.of T T) X, f.comp t = g := by
  obtain ⟨x,hx⟩ := hf (g (1 : T))
  refine ⟨LinearMap.toSpanSingleton T X x, LinearMap.ext ?_⟩
  intro c
  change f ((c : T) • x) = g c
  rw [map_smul,hx,← map_smul]
  change g ((c : T) * 1) = _
  rw [mul_one]

lemma freeExt (T : Type) [CommRing T] (K : G T) :
    Ext1Vanishes (groups T) (ModuleCat.of T T) K := by
  intro E u v h
  change G T at E
  change H K E at u
  change H E (ModuleCat.of T T) at v
  change Seq u v at h
  obtain ⟨s,hs⟩ := freeLift v h.2.1 LinearMap.id
  have vu : v.comp u = 0 := LinearMap.ext fun x => (h.2.2 _).mpr ⟨x,rfl⟩
  obtain ⟨r,hr⟩ := kerLift h (LinearMap.id - s.comp v) (by
    rw [LinearMap.comp_sub,← LinearMap.comp_assoc,hs,LinearMap.id_comp,
      LinearMap.comp_id,sub_self])
  refine ⟨r,LinearMap.ext fun x => h.1 ?_⟩
  have e := LinearMap.congr_fun hr (u x)
  change u (r (u x)) = u x
  change u (r (u x)) = u x - s (v (u x)) at e
  rw [e,show v (u x) = 0 from LinearMap.congr_fun vu x,map_zero,sub_zero]

abbrev Z := ModuleCat.of ℤ ℤ
abbrev S := ModuleCat.of ℤ (ZMod 2)
abbrev F := ModuleCat.of ℤ (ZMod 4)

def inj : H S F :=
  AddMonoidHom.toIntLinearMap
    ({ toFun := fun x : ZMod 2 => (x.val * 2 : ZMod 4)
       map_zero' := by decide
       map_add' := by decide } : ZMod 2 →+ ZMod 4)

def pr : H F S :=
  AddMonoidHom.toIntLinearMap
    ({ toFun := fun x : ZMod 4 => (x.val : ZMod 2)
       map_zero' := by decide
       map_add' := by decide } : ZMod 4 →+ ZMod 2)

lemma nonrig : ¬ Ext1Vanishes (groups ℤ) S S := by
  intro h
  have he : Seq inj pr := by
    refine ⟨?_,?_,?_⟩
    · change ∀ x y : ZMod 2, inj x = inj y → x = y
      decide
    · change ∀ y : ZMod 2, ∃ x : ZMod 4, pr x = y
      decide
    · change ∀ x : ZMod 4, pr x = (0 : ZMod 2) ↔ ∃ k : ZMod 2, inj k = x
      decide
  obtain ⟨r,hr⟩ := h (E := F) (u := inj) (v := pr) he
  change H F S at r
  change r.comp inj = LinearMap.id at hr
  have e : r (inj (1 : ZMod 2)) = (1 : ZMod 2) := LinearMap.congr_fun hr _
  have a : inj (1 : ZMod 2) = (1 : ZMod 4) + 1 := by decide
  rw [a,map_add,show ∀ x : ZMod 2, x + x = 0 by decide] at e
  exact zero_ne_one e


abbrev ZZ := ModuleCat.of ℤ (ℤ × ℤ)
def modTwo : H Z S := (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap
def cover : H ZZ S := modTwo.comp (LinearMap.fst ℤ ℤ ℤ)

lemma coverSurj : Function.Surjective cover := by
  intro y
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective (n := 2) y
  exact ⟨(x,0),hx⟩

lemma coverApprox : IsRightApprox (groups ℤ) (InAdd (groups ℤ) Z)
    (M₁ := ZZ) (N := S) cover := by
  constructor
  · let i : H ZZ (ModuleCat.of ℤ (ℤ × ℤ × PUnit)) :=
      (LinearMap.fst ℤ ℤ ℤ).prod ((LinearMap.snd ℤ ℤ ℤ).prod 0)
    let r : H (ModuleCat.of ℤ (ℤ × ℤ × PUnit)) ZZ :=
      (LinearMap.fst ℤ ℤ (ℤ × PUnit)).prod
        ((LinearMap.fst ℤ ℤ PUnit).comp (LinearMap.snd ℤ ℤ (ℤ × PUnit)))
    exact ⟨2,i,r,rfl⟩
  · exact fun g hw => liftAdd (C := groups ℤ) (D := ZZ) (N := S) (M := Z)
      cover (freeLift cover coverSurj) g hw


lemma coverNotMin : ¬ IsRightMinimal (C := groups ℤ) (M₁ := ZZ) (N := S) cover := by
  intro h
  let e : H ZZ ZZ := (LinearMap.fst ℤ ℤ ℤ).prod 0
  obtain ⟨r,hr,_⟩ := h e rfl
  change H ZZ ZZ at r
  change r.comp e = LinearMap.id at hr
  have a : r (0 : ZZ) = ((0,1) : ℤ × ℤ) := LinearMap.congr_fun hr ((0,1) : ℤ × ℤ)
  rw [map_zero] at a
  exact zero_ne_one (α := ℤ) (congrArg Prod.snd a)

lemma minimalKer {X : C.Obj → Prop} {K : C.Obj} {i : C.Hom K D} {f : C.Hom D N}
    (hc : ExtClosed C X) (hf : C.IsSES i f) (h : IsRightApprox C X f)
    (hm : IsRightMinimal f) (W : C.Obj) (hw : X W) : Ext1Vanishes C W K := by
  apply kernelExt hf
  intro P j q hj p pj
  obtain ⟨t,ht⟩ := h.2 p (hc hj h.1 hw)
  obtain ⟨b,hb,bh⟩ := hm (C.comp t j) (by rw [← C.comp_assoc,ht,pj])
  have fb : C.comp f b = f := by
    calc
      _ = C.comp (C.comp f (C.comp t j)) b := by rw [← C.comp_assoc f t,ht,pj]
      _ = f := by rw [C.comp_assoc f _ b,bh,C.comp_id]
  exact ⟨C.comp b t,by rw [C.comp_assoc,hb],by rw [← C.comp_assoc,fb,ht]⟩

end OMA.Aux_mo_224687

open OMA.S_mo_224687 OMA.Aux_mo_224687

theorem OMA.solution : type_of% @OMA.S_mo_224687.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro C M N d φ h
    refine ⟨⟨d,C.id _,C.id _,C.id_comp _⟩,?_⟩
    intro W g hw
    apply liftAdd (evalMor C φ) _ g hw
    intro a
    obtain ⟨c,hc⟩ := h a
    rw [hc]
    exact evalLift φ c
  · intro C M D N f gen h W a b e
    obtain ⟨Y,p,hy,hp⟩ := gen N
    obtain ⟨t,ht⟩ := h.2 p hy
    apply hp
    rw [← ht,← C.comp_assoc,e,C.comp_assoc]
  · intro C M D
    exact extAdd
  · intro C M K D N i f
    exact rigidKer
  · intro C X K D N i f
    exact minimalKer
  · intro C M D B N f
    exact reduce
  · let K := ModuleCat.of ℤ (LinearMap.ker cover)
    have h : Seq (K := K) (LinearMap.ker cover).subtype cover := by
      refine ⟨Subtype.val_injective,coverSurj,?_⟩
      intro x
      exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
    refine ⟨groups ℤ,Z,S,K,(LinearMap.ker cover).subtype,cover,S,LinearMap.id,
      (groups ℤ).zero S _,freeExt ℤ Z,h,coverApprox,coverNotMin,?_,freeExt ℤ K,
      nonrig,?_,?_,nonrig⟩
    · exact (groups ℤ).ses_epi (K := K) (E := ZZ) (N := S)
        (u := (LinearMap.ker cover).subtype) (v := cover) h
    · change Seq (K := S) (E := S) (X := ModuleCat.of ℤ PUnit) LinearMap.id 0
      exact ⟨fun _ _ e => e,fun _ => ⟨0,Subsingleton.elim _ _⟩,
        fun x => ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩⟩
    · refine ⟨selfAdd _ _,?_⟩
      intro W g _
      exact ⟨(groups ℤ).zero W S, (groups ℤ).zero_comp _ |>.trans
        ((groups ℤ).to_zeroObj_unique g).symm⟩

